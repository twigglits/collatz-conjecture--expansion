//! Kernel arithmetic and exact finite checks for the harmonic trace argument: fresh Lean builds
//! of the five sources with an axiom audit of the ten kernel theorems, the exact nested mask
//! tables and harmonic band bounds up to clock 16, and the inverse-path first-hit, nonfusion and
//! return-trace bounds for 134 targets. The all-depth fusion tail and the infinite harmonic
//! estimates remain written; no external analytic theorem or library is used. It replaced
//! `verify_harmonic_return_trace.py` and produces the same output.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_fraction::Fraction;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-harmonic-return-trace.rs";
const SOURCES: [&str; 5] = [
    "CollatzAffine.lean",
    "CollatzPacking.lean",
    "lean/CoalescenceTail.lean",
    "lean/IntegerReturnCesaro.lean",
    "lean/HarmonicReturnTrace.lean",
];
const THEOREMS: [&str; 10] = [
    "bounded_hit_growth", "hitting_source_span", "dyadic_band_span",
    "nonfusion_antitone", "mask_repeated_periods", "earlier_mask_band",
    "nested_mask_band", "cycle_count_positive", "positive_count_coefficient",
    "cycle_ratio_cap",
];
const PRIOR: &str = "results/count-return-clock/verification.json";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

// Checked integer arithmetic (Python integers do not wrap).
fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}
fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}
fn pow3(e: u32) -> u128 {
    3u128.checked_pow(e).expect("no overflow")
}
fn bit_length(x: u128) -> u32 {
    128 - x.leading_zeros()
}

fn fr(n: u128, d: u128) -> Fraction {
    Fraction::new(n, d)
}
fn fint(n: u128) -> Fraction {
    Fraction::from_int(n)
}

fn step(n: u128) -> u128 {
    if n & 1 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

/// `(states, odd counts)` of the first `t` steps from `n`.
fn path(n: u128, t: u32) -> (Vec<u128>, Vec<u32>) {
    let (mut states, mut counts) = (vec![n], vec![0u32]);
    for _ in 0..t {
        let last = *states.last().unwrap();
        counts.push(counts.last().unwrap() + u32::try_from(last & 1).expect("one bit"));
        states.push(step(last));
    }
    (states, counts)
}

/// The layers `{predecessor: odd count}` of the inverse tree of `n` up to depth `h`.
fn inverse_layers(n: u128, h: u32) -> Vec<HashMap<u128, u32>> {
    let mut layer = HashMap::from([(n, 0u32)]);
    let mut layers = vec![layer.clone()];
    for _ in 0..h {
        let mut next: HashMap<u128, u32> = HashMap::new();
        for (&x, &a) in &layer {
            assert!(!next.contains_key(&mul(2, x)));
            next.insert(mul(2, x), a);
            if x % 3 == 2 {
                let m = (mul(2, x) - 1) / 3;
                assert!(m > 0 && m & 1 == 1 && step(m) == x && !next.contains_key(&m));
                next.insert(m, a + 1);
            }
        }
        layer = next;
        layers.push(layer.clone());
    }
    layers
}

#[derive(Serialize)]
struct Pitfall {
    #[serde(rename = "T")]
    t: u32,
    source_interval: [u32; 2],
    actual_harmonic_mass: &'static str,
    #[serde(rename = "incorrect_qT_cap")]
    incorrect_q_t_cap: String,
    scope: &'static str,
}

type Masks = Vec<Vec<u128>>;

fn masks_and_bands(h: u32, counter: &mut Counter) -> (Masks, Vec<Fraction>, Pitfall) {
    let none = u128::MAX;
    let mut masks: Masks = (0..=h).map(|t| vec![none; 1usize << t]).collect();
    for r in 0..(1u128 << h) {
        let (xs, aa) = path(r, h);
        let (ys, bb) = path(r + 1, h);
        let mut last = 1u128;
        for t in 0..=h {
            let ti = usize::try_from(t).unwrap();
            let alive = u128::from(!(xs[ti] == ys[ti] && aa[ti] == bb[ti]));
            assert!(alive <= last);
            last = alive;
            if r < (1u128 << t) {
                masks[ti][usize::try_from(r).unwrap()] = alive;
                counter.add("direct_residue_mask_values", 1);
            }
            if aa[ti] > 0 {
                assert!(mul(pow3(aa[ti]), add(mul(3, r), 1)) <= mul(mul(3, 1u128 << t), xs[ti]));
                counter.add("positive_count_correction_bounds", 1);
            }
        }
    }
    assert!(masks.iter().all(|row| row.iter().all(|&v| v != none)));
    let q: Vec<Fraction> = masks
        .iter()
        .map(|row| fr(row.iter().sum::<u128>(), u128::try_from(row.len()).unwrap()))
        .collect();
    assert!(q[0] == Fraction::one());
    let mask = |t: u32, m: u128| masks[usize::try_from(t).unwrap()][usize::try_from(m % (1u128 << t)).unwrap()];
    let qi = |i: u32, t: u32| &q[usize::try_from(i.min(t)).unwrap()];
    for t in 0..=h {
        for j in 0..11u32 {
            let population: u128 = ((1u128 << j)..(1u128 << (j + 1))).map(|m| mask(t, m)).sum();
            assert!(fint(population) <= fint(1u128 << j) * qi(j, t));
            let mass: Fraction = ((1u128 << j)..(1u128 << (j + 1))).map(|m| fr(mask(t, m), m)).sum();
            assert!(mass <= *qi(j, t));
            counter.add("nested_binary_band_population_checks", 1);
            counter.add("exact_harmonic_binary_band_checks", 1);
        }
    }
    for t in 1..10u32 {
        let mut prefix = vec![Fraction::zero()];
        for m in 1..=1024u128 {
            let next = prefix.last().unwrap() + fr(mask(t, m), m);
            prefix.push(next);
        }
        for a in [1u128, 2, 3, 7, 15, 16, 31, 32, 63, 64, 127, 128, 255, 511] {
            for length in [1u128, 2, 7, 31, 63, 255, 512] {
                let b = a + length - 1;
                if b > 1024 {
                    continue;
                }
                let (j, k) = (bit_length(a) - 1, bit_length(b) - 1);
                let exact = &prefix[usize::try_from(b).unwrap()] - &prefix[usize::try_from(a - 1).unwrap()];
                let band_cap: Fraction = (j..=k).map(|i| qi(i, t)).sum();
                let coarse: Fraction = q[..usize::try_from(t).unwrap()].iter().sum::<Fraction>()
                    + fint(u128::from(k - j + 1)) * qi(t, t);
                assert!(exact <= band_cap && band_cap <= coarse);
                counter.add("exact_harmonic_interval_checks", 1);
            }
        }
    }
    assert!(masks[12][1] == 1 && q[12] < Fraction::one());
    let pitfall = Pitfall {
        t: 12,
        source_interval: [1, 1],
        actual_harmonic_mass: "1",
        incorrect_q_t_cap: q[12].to_string(),
        scope: "Finite counterexample to dropping the earlier-mask contribution.",
    };
    (masks, q, pitfall)
}

#[derive(Serialize)]
struct Example {
    target: u128,
    observed_period_through_cap: Option<u32>,
    nonfused_trace_at_cap: String,
    selected_return_trace_at_cap: String,
    normalized_first_hit_mass: String,
}

#[derive(Serialize)]
struct Traces {
    targets_checked: usize,
    finite_table_coefficient: u64,
    coefficient_scope: &'static str,
    examples: Vec<Example>,
}

fn trace_checks(h: u32, masks: &Masks, q: &[Fraction], counter: &mut Counter) -> Traces {
    let mut examples = Vec::new();
    let mut targets: Vec<u128> = (1..=128).collect();
    targets.extend([255, 511, 1023, 65535, (1u128 << 40) + 1, (1u128 << 80) + 17]);
    let hu = usize::try_from(h).unwrap();
    // This coefficient is valid only for the finite q[1:H+1] table.
    // It is not a proposed replacement for the all-depth written constant A.
    let tq = |t: usize| fint(u128::try_from(t).unwrap()) * q[t].pow(2);
    let mut cap2 = Fraction::one();
    for t in 1..=hu {
        cap2 = cap2.max(tq(t));
    }
    let finite_a = u64::try_from(cap2.floor().sqrt() + 1u32).expect("fits");
    let a2 = fint(u128::from(finite_a) * u128::from(finite_a));
    assert!((1..=hu).all(|t| tq(t) <= a2));
    let mask = |t: usize, m: u128| masks[t][usize::try_from(m % (1u128 << t)).unwrap()];
    for &n in &targets {
        let layers = inverse_layers(n, h);
        // t -> (m -> (first t, lam numerator 3^a, alive)); `first` is keyed by m
        let mut first: HashMap<u128, (usize, u128, u128)> = HashMap::new();
        let zero = || vec![Fraction::zero(); hu + 1];
        let (mut first_mass, mut nonfused_mass, mut selected_mass) = (zero(), zero(), zero());
        let mut seen: HashSet<u128> = HashSet::new();
        for (t, layer) in layers.iter().enumerate() {
            let tu = u32::try_from(t).unwrap();
            let lam = |a: u32| fr(pow3(a), 1u128 << t);
            for (&m, &a) in layer {
                let (xs, aa) = path(m, tu);
                let (ys, bb) = path(add(m, 1), tu);
                assert!(*xs.last().unwrap() == n && *aa.last().unwrap() == a);
                assert!(m <= mul(1u128 << t, n));
                assert!(mul(1u128 << t, add(n, 1)) <= mul(pow3(tu), add(m, 1)));
                assert!(mul(pow3(a), m) <= mul(1u128 << t, n));
                let same = xs.last() == ys.last() && aa.last() == bb.last();
                let alive = u128::from(!same);
                assert!(alive == mask(t, m));
                let l = lam(a);
                if alive == 1 {
                    nonfused_mass[t] += &l;
                }
                if t > 0 && m % 2 == 0 && aa.last() == bb.last() && alive == 1 {
                    selected_mass[t] += &l;
                }
                match first.get(&m) {
                    None => {
                        assert!(xs.iter().position(|&x| x == n).unwrap() == t);
                        first.insert(m, (t, pow3(a), alive));
                        if alive == 1 {
                            first_mass[t] += &l;
                        }
                    }
                    Some(&(tau, _, first_alive)) => assert!(tau < t && alive <= first_alive),
                }
                seen.insert(m);
                counter.add("actual_inverse_paths_and_weight_bounds", 1);
            }
            let (a0, b0) = (*seen.iter().min().unwrap(), *seen.iter().max().unwrap());
            assert!(b0 <= mul(mul(2, pow3(tu)), a0));
            assert!(u64::from(bit_length(b0)) + 1 <= u64::from(bit_length(a0)) + 2 * u64::from(tu) + 2);
            counter.add("finite_predecessor_span_bounds", 1);
        }

        let mut t = 1usize;
        while t <= hu {
            let hh = (2 * t - 1).min(hu);
            let sources: HashSet<u128> = layers[..=hh].iter().flat_map(|l| l.keys().copied()).collect();
            let (a0, b0) = (*sources.iter().min().unwrap(), *sources.iter().max().unwrap());
            let (lo, hi) = (usize::try_from(bit_length(a0) - 1).unwrap(), usize::try_from(bit_length(b0) - 1).unwrap());
            assert!(hi - lo + 1 <= 4 * t);
            let block: Vec<(&u128, &(usize, u128, u128))> =
                first.iter().filter(|(_, d)| t <= d.0 && d.0 <= hh).collect();
            let actual: Fraction = block
                .iter()
                .map(|&(_, &(tau, num, alive))| fr(mul(num, alive), 1u128 << tau) / fint(n))
                .sum();
            let marked: Fraction = block.iter().map(|&(&m, _)| fr(mask(t, m), m)).sum();
            let band_bound: Fraction = (lo..=hi).map(|j| &q[j.min(t)]).sum();
            let cap = q[..t].iter().sum::<Fraction>() + fint(u128::try_from(4 * t).unwrap()) * &q[t];
            assert!(actual <= marked && marked <= band_bound && band_bound <= cap);
            assert!(actual.pow(2) <= fint(36 * u128::try_from(t).unwrap()) * &a2);
            counter.add("exact_first_hit_clock_blocks", 1);
            t *= 2;
        }

        let (xs, aa) = path(n, h);
        let period = (1..=hu).find(|&r| xs[r] == n);
        let g = if let Some(r) = period {
            assert!(aa[r] > 0);
            assert!(mul(add(mul(3, n), 1), pow3(aa[r])) <= mul(mul(3, n), 1u128 << r));
            let rho = fr(pow3(aa[r]), 1u128 << r);
            let g = Fraction::one() / (Fraction::one() - &rho);
            assert!(Fraction::zero() < rho && rho < Fraction::one() && g <= fint(add(mul(3, n), 1)));
            counter.add("actual_cycle_factor_checks", 1);
            g
        } else {
            // Only the finite window has no repetition; no nonperiodicity claim.
            Fraction::one()
        };
        let bound = |hh: usize| fint(625 * u128::try_from(hh).unwrap()) * &a2;
        for hh in 1..=hu {
            let fh: Fraction = first_mass[..=hh].iter().sum();
            let zh: Fraction = nonfused_mass[..=hh].iter().sum();
            let kh: Fraction = selected_mass[..=hh].iter().sum();
            assert!(Fraction::zero() <= kh && kh <= zh && zh <= &g * &fh);
            if period.is_none() {
                assert!(zh == fh);
            }
            assert!((&fh / fint(n)).pow(2) <= bound(hh));
            assert!((&zh / (fint(n) * &g)).pow(2) <= bound(hh));
            counter.add("finite_nonfusion_and_return_trace_bounds", 1);
        }
        if [1u128, 2, 3, 27, 128, (1 << 40) + 1, (1 << 80) + 17].contains(&n) {
            examples.push(Example {
                target: n,
                observed_period_through_cap: period.map(|r| u32::try_from(r).unwrap()),
                nonfused_trace_at_cap: nonfused_mass.iter().sum::<Fraction>().to_string(),
                selected_return_trace_at_cap: selected_mass.iter().sum::<Fraction>().to_string(),
                normalized_first_hit_mass: (first_mass.iter().sum::<Fraction>() / fint(n)).to_string(),
            });
        }
    }
    Traces {
        targets_checked: targets.len(),
        finite_table_coefficient: finite_a,
        coefficient_scope: "Valid only for the finite mask table; not an all-depth fusion-tail claim.",
        examples,
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: f64,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

/// The `'name' depends on axioms: [..]` or `'name' does not depend on any axioms` lines
/// of the Lean output, as the regex with the multiline flag found them.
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

fn build_lean(root: &Path, out: &Path, directory: &Path) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_roots(&text);
            assert!(roots.len() == THEOREMS.len());
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("HarmonicReturnTrace.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            elapsed_seconds: elapsed,
            fresh_build: true,
            native_computation_used: false,
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct MaskMean {
    #[serde(rename = "L")]
    l: usize,
    #[serde(rename = "qL")]
    q_l: String,
}

#[derive(Serialize)]
struct Replay {
    clock_cap: u32,
    counts: Counter,
    mask_means: Vec<MaskMean>,
    small_source_pitfall: Pitfall,
    traces: Traces,
    asymptotic_scope: &'static str,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 3],
    finite_scope: Counter,
    floating_scope: &'static str,
    written_scope: [&'static str; 5],
    external_scope: &'static str,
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
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/harmonic-return-trace");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-harmonic-trace-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let (h, mut counter) = (16u32, Counter::new());
    let (masks, q, pitfall) = masks_and_bands(h, &mut counter);
    println!("Exact nested masks and harmonic bands passed.");
    let traces = trace_checks(h, &masks, &q, &mut counter);
    let replay = Replay {
        clock_cap: h,
        counts: counter.clone(),
        mask_means: q.iter().enumerate().map(|(l, v)| MaskMean { l, q_l: v.to_string() }).collect(),
        small_source_pitfall: pitfall,
        traces,
        asymptotic_scope: "None. Infinite tail and harmonic bounds remain written.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/HARMONIC-RETURN-TRACE.md", PRIOR, "results/harmonic-return-trace/replay.json"].map(String::from));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut validated = OrderedMap::new();
    validated.insert(PRIOR, hashes.len());
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root.join(f)));
    }
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        kernel_scope: [
            "Shifted source growth, target-independent predecessor span and binary band count.",
            "Nested nonfusion masks and exact complete-period populations.",
            "Positive odd correction and the cycle factor bound G_n <= 3*n+1.",
        ],
        finite_scope: counter.clone(),
        floating_scope: "None in verification decisions.",
        written_scope: [
            "Harmonic mask mass on binary source bands, including small sources.",
            "Nonfused first-hit mass is at most 25*A*n*sqrt(H), uniformly in n.",
            "K*_(0,H)(n) <= Z_H(n) <= 350*C_star*n*G_n*sqrt(H).",
            "Independent quantitative fixed-target Cesaro decay and normalized moving-target bound.",
            "Finite time-discounted integer trace for sigma>1/2 and a square-root Abel rate.",
        ],
        external_scope: "None. The existing written local fusion tail is reused; no external analytic result or compiled library is required.",
        not_proved: [
            "Finite total occupation at each positive integer.",
            "Unnormalized uniform decay for arbitrarily growing targets or pointwise decay of individual return layers.",
            "Actual-gradient criterion Q, exclusion of escape or additional cycles, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!(
        "{}",
        serde_json::to_string_pretty(&Summary {
            status: "passed",
            kernel_roots: THEOREMS.len(),
            finite_counts: counter,
            external_analytic_dependencies: false,
        })
        .unwrap()
    );
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: Counter,
    external_analytic_dependencies: bool,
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
    fn steps_and_inverse_layers_agree() {
        assert_eq!(path(3, 3), (vec![3, 5, 8, 4], vec![0, 1, 2, 2]));
        let layers = inverse_layers(8, 2);
        assert_eq!(layers[1], HashMap::from([(16, 0), (5, 1)]));
        assert_eq!(bit_length(1024), 11);
    }
}
