//! Exact finite ordinary-clock replay for the censored deficit criterion: for every source up to
//! 2^14 the exact ordinary weights, censored cells and deficits at the sampled clocks, summed into
//! enclosures at scale 2^-96 and compared with the authenticated weighted-dissipation record, after
//! authenticating four prior records, with a fresh Lean build of three files. The limiting phase
//! law and its zero value remain written claims. It reproduces the output of the Python script
//! `verify_censored_deficit_clock.py`.

#[path = "../prearrival_deficit_transfer.rs"]
mod prearrival_deficit_transfer;
#[path = "../weighted_dissipation.rs"]
mod weighted_dissipation;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use prearrival_deficit_transfer::{Deficits, Enclosure, Ratio, ratio};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};
use weighted_dissipation::{ordinary, path_to_one};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/censored-deficit-clock";
const SELF_PATH: &str = "src/bin/verify-censored-deficit-clock.rs";
const PREARRIVAL_PATH: &str = "src/prearrival_deficit_transfer.rs";
const WEIGHTED_PATH: &str = "src/weighted_dissipation.rs";
const SOURCES: [&str; 3] =
    ["lean/DeficitLimitLaw.lean", "lean/DeficitClockMoment.lean", "lean/CensoredDeficitClock.lean"];
const THEOREMS: [&str; 10] = [
    "cell_accounting", "cell_bounds", "censored_sum_accounting", "censored_sum_bounds",
    "stopped_is_shorter_prefix", "cell_truncation_bound", "one_odd_loss_floor",
    "positive_density_forces_loss", "bad_mass_partition", "integer_clock_above_transition",
];
const PRIOR: [&str; 4] = [
    "results/weighted-dissipation/verification.json",
    "results/clocked-minimum/verification.json",
    "results/deficit-tail-profile/verification.json",
    "results/known-basin-nonfusion-trace/verification.json",
];
const EXPONENTS: [u64; 5] = [6, 8, 10, 12, 14];
const MULTIPLIERS: [u64; 6] = [0, 2, 4, 8, 12, 16];
const FIELD_NAMES: usize = 5;

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn precision() -> BigInt {
    BigInt::one() << 96usize
}

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-censored-clock-")`.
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
    let path = env::temp_dir().join(format!("collatz-censored-clock-{suffix}"));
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
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("CensoredDeficitClock.{t}")).collect();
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

/// `add(pair, value)`: the multiples of `2^-96` that enclose `value`, added to the endpoints.
fn add(pair: &mut Pair, value: &Fraction) {
    let num = value.numerator() * precision();
    let den = value.denominator();
    let (mut lo, mut rem) = (&num / den, &num % den);
    if rem.is_negative() {
        lo -= 1;
        rem += den;
    }
    pair[1] += &lo + BigInt::from(u8::from(!rem.is_zero()));
    pair[0] += lo;
}

fn interval(pair: &Pair, denominator: &BigInt) -> Enclosure {
    let scale = denominator * precision();
    Enclosure {
        lower: ratio(&Fraction::new(pair[0].clone(), scale.clone())),
        upper: ratio(&Fraction::new(pair[1].clone(), scale)),
    }
}

fn frac(r: &Ratio) -> Fraction {
    Fraction::new(r.0.clone(), r.1.clone())
}

fn overlaps(a: &Enclosure, b: &Enclosure) -> bool {
    frac(&a.lower) <= frac(&b.upper) && frac(&b.lower) <= frac(&a.upper)
}

#[derive(PartialEq)]
struct Values {
    weight: Fraction,
    censored_cell: Fraction,
    censored_deficit: Fraction,
    uncensored_deficit: Fraction,
    arrived_weight: Fraction,
    hit: bool,
}

impl Values {
    fn field(&self, i: usize) -> &Fraction {
        [&self.weight, &self.censored_cell, &self.censored_deficit, &self.uncensored_deficit, &self.arrived_weight][i]
    }
}

fn clock_values(t: u64, weights: &[Fraction], deficits: &[Fraction]) -> Values {
    let arrival = u64::try_from(weights.len() - 1).expect("fits");
    let last_w = &weights[weights.len() - 1];
    let last_d = &deficits[deficits.len() - 1];
    let (w, raw, censored, hit);
    if t < arrival {
        let i = usize::try_from(t).expect("fits");
        w = weights[i].clone();
        raw = deficits[i].clone();
        censored = deficits[i].clone();
        hit = false;
    } else {
        let age = t - arrival;
        let (q, r) = (age / 3, age % 3);
        let factor = Fraction::new(3, 4).pow(i64::try_from(q).expect("fits"));
        let cycle_weight = &factor * if r != 0 { Fraction::new(3, 4) } else { Fraction::one() };
        let tail = [Fraction::zero(), Fraction::one(), Fraction::new(7, 4)][usize::try_from(r).expect("fits")].clone();
        let cycle_sum = fi(10) * (Fraction::one() - &factor) + &factor * tail;
        w = last_w * &cycle_weight;
        censored = last_d.clone();
        raw = last_d + fi(age) - last_w * cycle_sum;
        hit = true;
    }
    let z = if hit { Fraction::zero() } else { Fraction::one() - &w };
    let post = if hit { w.clone() } else { Fraction::zero() };
    assert!(z == Fraction::one() - fi(u8::from(hit)) - &w + &post);
    assert!(!z.is_negative() && z <= Fraction::one() && !censored.is_negative() && censored <= fi(t));
    assert!(censored <= raw && censored <= *last_d);
    Values { weight: w, censored_cell: z, censored_deficit: censored, uncensored_deficit: raw, arrived_weight: post, hit }
}

/// Computes `A_horizon` with bounded work, without needing a later arrival.
fn bounded_censored_deficit(n: &BigInt, horizon: u64) -> (Fraction, Option<u64>) {
    assert!(n.is_positive());
    let (mut x, mut w, mut deficit) = (n.clone(), Fraction::one(), Fraction::zero());
    for t in 0..horizon {
        if x.is_one() {
            return (deficit, Some(t));
        }
        deficit += Fraction::one() - &w;
        if is_odd(&x) {
            let three_x: BigInt = &x * 3;
            w *= Fraction::new(three_x.clone(), three_x + 1);
        }
        x = ordinary(&x);
    }
    let arrived = x.is_one();
    (deficit, if arrived { Some(horizon) } else { None })
}

struct Sums {
    fields: [Pair; FIELD_NAMES],
    hit: u64,
}

#[derive(Serialize)]
struct Row {
    source_cutoff: u64,
    binary_exponent: u64,
    ordinary_clock: u64,
    clock_per_binary_exponent: Ratio,
    hit_fraction: Ratio,
    weight: Enclosure,
    censored_cell: Enclosure,
    censored_deficit: Enclosure,
    uncensored_deficit: Enclosure,
    arrived_weight: Enclosure,
    censored_deficit_per_binary_exponent: Enclosure,
    uncensored_deficit_per_binary_exponent: Enclosure,
}

#[derive(Serialize)]
struct Replay {
    source_interval_inclusive: [u64; 2],
    rows: Vec<Row>,
    counts: Counter,
    integer_clock_margin: u64,
    scope: &'static str,
}

fn read_json(name: &str) -> serde_json::Value {
    serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap()
}

fn json_int(value: &serde_json::Value) -> BigInt {
    value.as_number().expect("a number").to_string().parse::<BigInt>().expect("an integer")
}

fn json_enclosure(lower: &serde_json::Value, upper: &serde_json::Value) -> Enclosure {
    let r = |v: &serde_json::Value| {
        let a = v.as_array().expect("a pair");
        assert!(a.len() == 2);
        Ratio(json_int(&a[0]), json_int(&a[1]))
    };
    Enclosure { lower: r(lower), upper: r(upper) }
}

fn replay(counts: &mut Counter) -> Replay {
    let previous = read_json("results/weighted-dissipation/replay.json");
    let max_exp = *EXPONENTS.iter().max().unwrap();
    let mut old: HashMap<(u64, u64), serde_json::Value> = HashMap::new();
    for r in previous["finite_clock_checks"]["rows"].as_array().expect("rows") {
        let (x, t) = (r["source_cutoff"].as_u64().unwrap(), r["ordinary_clock"].as_u64().unwrap());
        if x <= 1 << max_exp {
            old.insert((x, t), r.clone());
        }
    }
    let mut populations: Vec<(u64, Vec<(u64, Sums)>)> = Vec::new();
    for k in EXPONENTS {
        let x = 1u64 << k;
        let mut clocks: BTreeSet<u64> = MULTIPLIERS.iter().map(|b| b * k).collect();
        clocks.extend(old.keys().filter(|(c, _)| *c == x).map(|(_, t)| *t));
        populations.push((
            k,
            clocks.into_iter().map(|t| (t, Sums { fields: std::array::from_fn(|_| pair()), hit: 0 })).collect(),
        ));
    }
    let mut memo = Deficits::new();
    let maximum_clock = populations.iter().flat_map(|(_, p)| p.iter().map(|(t, _)| *t)).max().unwrap();
    for n in 1u64..=(1 << max_exp) {
        let states = path_to_one(&big(n));
        let (mut weights, mut deficits) = (vec![Fraction::one()], vec![Fraction::zero()]);
        let (mut odd, mut extra) = (0u32, Fraction::zero());
        for (t, x) in states[..states.len() - 1].iter().enumerate() {
            let d = deficits.last().unwrap() + Fraction::one() - weights.last().unwrap();
            deficits.push(d);
            let mut w = weights.last().unwrap().clone();
            if is_odd(x) {
                let three_x: BigInt = x * 3;
                w *= Fraction::new(three_x.clone(), three_x + 1);
                odd += 1;
                extra += Fraction::one() - &w;
            }
            weights.push(w.clone());
            let shift = u32::try_from(t + 1).expect("fits") - odd;
            assert!(w == Fraction::new(big(n) * BigInt::from(3).pow(odd), BigInt::from(2).pow(shift) * &states[t + 1]));
            counts.add("independent_ordinary_weight_steps", 1);
        }
        let big_t = u64::try_from(states.len() - 1).expect("fits");
        let (shortcut_t, shortcut_d) = memo.get(&big(n), counts);
        assert!(big_t == shortcut_t + u64::from(odd));
        let last_d = deficits.last().unwrap();
        assert!(*last_d == &shortcut_d + &extra);
        assert!(shortcut_d <= *last_d && *last_d <= fi(2) * &shortcut_d);
        counts.add("independent_complete_first_arrivals", 1);
        counts.add("exact_ordinary_shortcut_clock_and_deficit_comparisons", 1);

        let finite_clock = 8 * max_exp;
        let (bounded, found_arrival) = bounded_censored_deficit(&big(n), finite_clock);
        assert!(bounded == clock_values(finite_clock, &weights, &deficits).censored_deficit);
        assert!(found_arrival == if big_t <= finite_clock { Some(big_t) } else { None });
        counts.add("independent_bounded_prefix_computations", 1);
        if found_arrival.is_none() {
            counts.add("alive_at_cutoff_not_classified_as_nonconvergent", 1);
        }

        // An independently advanced bounded prefix checks the closed cycle
        // formulas and the first-arrival cutoff at every clock, not just samples.
        if n <= 128 {
            let (mut x, mut w, mut raw, mut censored, mut hit) =
                (big(n), Fraction::one(), Fraction::zero(), Fraction::zero(), n == 1);
            for t in 0..=maximum_clock {
                let current = clock_values(t, &weights, &deficits);
                let expected = Values {
                    weight: w.clone(),
                    censored_cell: if hit { Fraction::zero() } else { Fraction::one() - &w },
                    censored_deficit: censored.clone(),
                    uncensored_deficit: raw.clone(),
                    arrived_weight: if hit { w.clone() } else { Fraction::zero() },
                    hit,
                };
                assert!(current == expected);
                raw += Fraction::one() - &w;
                if !hit {
                    censored += Fraction::one() - &w;
                }
                if is_odd(&x) {
                    let three_x: BigInt = &x * 3;
                    w *= Fraction::new(three_x.clone(), three_x + 1);
                }
                x = ordinary(&x);
                hit |= x.is_one();
                counts.add("independent_every_clock_censor_and_cycle_checks", 1);
            }
        }

        for (k, pop) in populations.iter_mut() {
            if n > 1 << *k {
                continue;
            }
            for (t, sums) in pop.iter_mut() {
                let values = clock_values(*t, &weights, &deficits);
                for (i, p) in sums.fields.iter_mut().enumerate() {
                    add(p, values.field(i));
                }
                sums.hit += u64::from(values.hit);
                counts.add("exact_population_source_clock_checks", 1);
            }
        }
        if [1024, 4096, 16384].contains(&n) {
            println!("Exact ordinary paths and censored clocks through {n} passed.");
        }
    }

    let mut rows = Vec::new();
    for (k, pop) in &populations {
        let x = 1u64 << k;
        for (t, sums) in pop {
            let [w, z, cd, ud, post] = std::array::from_fn(|i| interval(&sums.fields[i], &big(x)));
            let hit = Fraction::new(sums.hit, x);
            let accounting = Enclosure {
                lower: ratio(&(Fraction::one() - &hit - frac(&w.upper) + frac(&post.lower))),
                upper: ratio(&(Fraction::one() - &hit - frac(&w.lower) + frac(&post.upper))),
            };
            assert!(overlaps(&z, &accounting));
            counts.add("exact_population_accounting_enclosures", 1);
            if let Some(earlier) = old.get(&(x, *t)) {
                let prior = json_enclosure(&earlier["mean_weight_lower"], &earlier["mean_weight_upper"]);
                assert!(overlaps(&w, &prior));
                counts.add("authenticated_prior_weight_mean_comparisons", 1);
            }
            rows.push(Row {
                source_cutoff: x,
                binary_exponent: *k,
                ordinary_clock: *t,
                clock_per_binary_exponent: ratio(&Fraction::new(*t, *k)),
                hit_fraction: ratio(&hit),
                weight: w,
                censored_cell: z,
                censored_deficit: cd,
                uncensored_deficit: ud,
                arrived_weight: post,
                censored_deficit_per_binary_exponent: interval(&sums.fields[2], &big(k * x)),
                uncensored_deficit_per_binary_exponent: interval(&sums.fields[3], &big(k * x)),
            });
        }
    }

    assert!(4u32.pow(8) > 2u32.pow(3) * 3u32.pow(8));
    Replay {
        source_interval_inclusive: [1, 1 << max_exp],
        rows,
        counts: counts.clone(),
        integer_clock_margin: u64::from(4u32.pow(8) - 2u32.pow(3) * 3u32.pow(8)),
        scope: "Finite exact source means only. All sample arrivals are independently reached; an alive flag at a finite cutoff never asserts nonconvergence. No asymptotic error or limiting mass is estimated.",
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
    map_scope: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    kernel_scope: [&'static str; 2],
    written_scope: [&'static str; 4],
    analytic_scope: &'static str,
    external_scope: &'static str,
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
        assert!(record["status"] == "passed");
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
            SELF_PATH, PREARRIVAL_PATH, WEIGHTED_PATH, "docs/CENSORED-DEFICIT-CLOCK.md",
            "docs/WEIGHTED-DISSIPATION.md", "docs/CLOCKED-MINIMUM.md", "docs/DEFICIT-TAIL-PROFILE.md",
            "docs/PREDECESSOR-DENSITY-REVIEW.md",
        ]
        .map(String::from),
    );
    files.extend(PRIOR.map(String::from));
    files.extend(
        ["results/weighted-dissipation/replay.json", "results/censored-deficit-clock/replay.json"]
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
        map_scope: "Ordinary Collatz; all clocks in the new note and replay are ordinary.",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        kernel_scope: [
            "Finite censored-cell accounting, bounds and a finite stopped-prefix identity.",
            "Positive odd-step loss, a positive-density/loss comparison, mass partition and the exact 8k-clock comparison.",
        ],
        written_scope: [
            "The censored instantaneous mean at c log X tends to zero below kappa and to b=1-r_B-d above it.",
            "The integrated deficit mean divided by log X tends locally uniformly in c to b(c-kappa)_+, including at the critical coefficient.",
            "Zero b is equivalent to natural density one of the basin of one.",
            "With external positive predecessor density, vanishing of the all-source mean A_(8k)/(k 2^k) is equivalent to full positive-integer Collatz.",
        ],
        analytic_scope: "The clock and total-variation inputs remain the earlier local WRITTEN arguments. Bounded integration needs no lifetime-deficit uniform integrability.",
        external_scope: "Only the pointwise equivalence uses external predecessor-density positivity. Prior local records and their retained provenance are authenticated; no new external build or missing-source replay is claimed.",
        literature_scope: "Inselmann arXiv:2402.03276v3 was rechecked as context: its mean-clock upper conclusion assumes O(log n) total stopping times. It is not an input to the new argument.",
        floating_scope: "No floating-point verification decisions. Population intervals use directed integer rounding at scale 2^96; all replay clocks are exact integers.",
        not_proved: [
            "The required all-source zero limit, b=0, or any effective asymptotic error bound.",
            "Uniform integrability or a finite limiting mean of the known-basin lifetime deficit.",
            "A direct bound for the rare-pair prearrival cost, negative arrival advances, or postarrival drift.",
            "Escape exclusion, exclusion of other positive cycles, or full Collatz.",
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
        add(&mut p, &Fraction::new(1, 3));
        let third = precision() / 3;
        assert!(p[0] == third && p[1] == &third + 1);
        let mut q = pair();
        add(&mut q, &Fraction::new(1, 2));
        assert!(q[0] == q[1] && q[0] == precision() / 2);
    }

    #[test]
    fn the_clock_after_arrival_follows_the_three_step_cycle() {
        // n = 1: weight 1 at clock 0, then 3/4 after one more step, 3/4 * 3/4 after two.
        let (w, d) = (vec![Fraction::one()], vec![Fraction::zero()]);
        let v = clock_values(1, &w, &d);
        assert!(v.hit && v.weight == Fraction::new(3, 4));
        assert!(v.censored_deficit.is_zero());
    }
}
