//! Exact finite inputs for the written stopped-correction moment bounds: direct affine correction
//! identities for all residues up to depth 13, the exact bounded stopping laws and finite return
//! tails, the prescribed descent paths, exact rational constants, the checks of three earlier
//! records, and the fresh Lean builds. Infinite stopping, probabilities, real powers, and energy
//! consequences remain written arguments. No floating arithmetic is used in decisions.
//! It replaced `verify_return_correction_moments.py` and produces the same output.

use collatz_search::python_dict::Counter;
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-return-correction-moments.rs";
const SOURCE: &str = "lean/ReturnCorrectionMoments.lean";
const SOURCES: [&str; 6] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    SOURCE,
];
const PRIOR: [&str; 3] = [
    "results/count-return-control/verification.json",
    "results/count-return-clock/verification.json",
    "results/return-image-bounds/verification.json",
];
const THEOREMS: [&str; 12] = [
    "numerator_snoc", "numerator_lift", "numerator_children", "four_pow",
    "stopped_correction_identity", "clock_numerator_bound", "stopped_slope_identity",
    "boundary_clock_budget", "quarter_root_constants", "quarter_drift_constants",
    "prescribed_attempt_constants", "odd_offset_bit_bound",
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

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

// Checked integer arithmetic (Python integers do not wrap).
fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("no overflow")
}
fn sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b).expect("no overflow")
}
fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}
fn pow3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}
fn pow2(e: i128) -> i128 {
    2i128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

/// `Fraction(n, d)` of two machine integers.
fn frac(n: i128, d: i128) -> Fraction {
    Fraction::new(BigInt::from(n), BigInt::from(d))
}

/// `[x.numerator, x.denominator]`.
fn rational(x: &Fraction) -> [i128; 2] {
    [
        i128::try_from(x.numerator().clone()).expect("fits in i128"),
        i128::try_from(x.denominator().clone()).expect("fits in i128"),
    ]
}

fn step(n: i128) -> i128 {
    if n & 1 == 1 { add(mul(3, n), 1).div_euclid(2) } else { n.div_euclid(2) }
}

/// `(n after h steps, number of odd values met, 2^h*n - 3^a*start)`.
fn direct(mut n: i128, h: i128) -> (i128, i128, i128) {
    let (start, mut a) = (n, 0);
    for _ in 0..h {
        a += n & 1;
        n = step(n);
    }
    (n, a, sub(mul(pow2(h), n), mul(pow3(a), start)))
}

#[derive(Serialize)]
struct Correction {
    maximum_full_period_depth: i128,
    scope: &'static str,
}

fn correction_checks(counts: &mut Counter) -> Correction {
    for h in 0..14i128 {
        let q = pow2(h);
        let (mut correction_mass, mut slope_mass) = (0i128, 0i128);
        for n in 0..q {
            let (x, a, big_n) = direct(n, h);
            let (_, lifted_a, lifted_n) = direct(add(n, q), h);
            let (_, _, left_n) = direct(n, h + 1);
            let (_, _, right_n) = direct(add(n, q), h + 1);
            assert!(big_n >= 0 && lifted_a == a && lifted_n == big_n);
            assert!(left_n == add(mul(pow3(x & 1), big_n), mul(q, x & 1)));
            assert!(add(left_n, right_n) == add(mul(4, big_n), q));
            correction_mass = add(correction_mass, big_n);
            slope_mass = add(slope_mass, pow3(a));
            counts.add("direct_affine_child_identities", 1);
        }
        assert!(mul(4, correction_mass) == mul(h, pow2(2 * h)));
        assert!(slope_mass == pow2(2 * h));
        counts.add("full_period_correction_and_slope_masses", 1);
    }
    Correction {
        maximum_full_period_depth: 13,
        scope: "Direct integer iteration, including n=0; no assumed moment law.",
    }
}

#[derive(Serialize)]
struct Row {
    separation: i128,
    gap_boundary: i128,
    horizon: i128,
    truncated_clock_mean: [i128; 2],
    each_correction_mean: [i128; 2],
    each_stopped_slope_mean: [i128; 2],
    upper_exit_mass: [i128; 2],
    unresolved_prefixes: usize,
}

#[derive(Serialize)]
struct Stopped {
    horizon: i128,
    separations: [i128; 13],
    barriers: [i128; 6],
    rows: Vec<Row>,
    tail_scope: &'static str,
}

/// One live prefix: `(r, x, y, a, b, N1, N2)`.
type Live = (i128, i128, i128, i128, i128, i128, i128);

fn stopped_checks(counts: &mut Counter) -> Stopped {
    let horizon: i128 = 14;
    let r400 = 400i128.pow(4);
    let separations: [i128; 13] = [1, 2, 3, 4, 5, 7, 15, 31, 255, 1023, r400 - 1, r400, (1 << 35) - 1];
    let barriers: [i128; 6] = [1, 2, 3, 4, 8, horizon + 1];
    let thresholds: [i128; 6] = [1, 2, 4, 16, 64, 256];
    let mut rows = Vec::new();
    for d in separations {
        for k in barriers {
            let mut live: Vec<Live> = vec![(0, 0, d, 0, 0, 0, 0)];
            let (mut closed_probability, mut closed_clock, mut upper_exit) = (0i128, 0i128, 0i128);
            let (mut closed_b1, mut closed_b2, mut closed_a1, mut closed_a2) = (0i128, 0i128, 0i128, 0i128);
            let mut return_tails = [[0i128; 6]; 3];
            let (mut clock, mut mass, mut b1, mut a1) = (0i128, 0i128, 0i128, 0i128);
            for h in 1..=horizon {
                closed_probability *= 2;
                closed_clock *= 2;
                upper_exit *= 2;
                closed_b1 = mul(closed_b1, 4);
                closed_b2 = mul(closed_b2, 4);
                closed_a1 = mul(closed_a1, 4);
                closed_a2 = mul(closed_a2, 4);
                for row in return_tails.iter_mut() {
                    for x in row.iter_mut() {
                        *x *= 2;
                    }
                }
                let q = pow2(h - 1);
                let mut following: Vec<Live> = Vec::new();
                for &(r, x, y, a, b, n1, n2) in &live {
                    for bit in [0i128, 1] {
                        let r1 = add(r, mul(bit, q));
                        let (x0, y0) = (add(x, mul(bit, pow3(a))), add(y, mul(bit, pow3(b))));
                        let (ex, ey) = (x0 & 1, y0 & 1);
                        let (x1, y1) = (step(x0), step(y0));
                        let (a1_, b1_) = (a + ex, b + ey);
                        let c1 = add(mul(pow3(ex), n1), mul(q, ex));
                        let c2 = add(mul(pow3(ey), n2), mul(q, ey));
                        assert!(c1 == sub(mul(2 * q, x1), mul(pow3(a1_), r1)));
                        assert!(c2 == sub(mul(2 * q, y1), mul(pow3(b1_), add(r1, d))));
                        if h <= 7 || r1 % 257 == 0 {
                            assert!(direct(r1, h) == (x1, a1_, c1));
                            assert!(direct(add(r1, d), h) == (y1, b1_, c2));
                            counts.add("direct_stopped_endpoint_replays", 2);
                        }
                        counts.add("actual_stopping_tree_edges", 1);
                        let gap = (a1_ - b1_).abs();
                        if gap == 0 || gap == k {
                            closed_probability += 1;
                            closed_clock += h;
                            closed_b1 = add(closed_b1, c1);
                            closed_b2 = add(closed_b2, c2);
                            closed_a1 = add(closed_a1, pow3(a1_));
                            closed_a2 = add(closed_a2, pow3(b1_));
                            upper_exit += i128::from(gap == k);
                            if gap == 0 {
                                for (i, l) in thresholds.iter().enumerate() {
                                    return_tails[0][i] += i128::from(c1 > mul(mul(*l, 2), q));
                                    return_tails[1][i] += i128::from(c2 > mul(mul(*l, 2), q));
                                    return_tails[2][i] += i128::from((x1 - y1).abs() > *l);
                                }
                            }
                        } else {
                            following.push((r1, x1, y1, a1_, b1_, c1, c2));
                        }
                    }
                }
                live = following;
                mass = pow2(h);
                let sum = |f: &dyn Fn(&Live) -> i128| live.iter().fold(0i128, |t, row| add(t, f(row)));
                b1 = add(closed_b1, sum(&|row| row.5));
                let b2 = add(closed_b2, sum(&|row| row.6));
                a1 = add(closed_a1, sum(&|row| pow3(row.3)));
                let a2 = add(closed_a2, sum(&|row| pow3(row.4)));
                clock = add(closed_clock, mul(h, i128::try_from(live.len()).expect("fits")));
                assert!(closed_probability + i128::try_from(live.len()).expect("fits") == mass);
                assert!(mul(4, b1) == mul(mass, clock) && mul(mass, clock) == mul(4, b2));
                assert!(a1 == mul(mass, mass) && mul(mass, mass) == a2);
                assert!(
                    mul(2, add(add(mul(d, a1), b1), b2)) == add(mul(mul(2, d), mul(mass, mass)), mul(mass, clock))
                );
                assert!(clock <= mul(h.min(sub(mul(9, k), 8)), mass));
                if d & 1 == 1 {
                    assert!(add(mul(k, upper_exit), sum(&|row| (row.3 - row.4).abs())) == mass);
                } else {
                    assert!(live.is_empty() && upper_exit == 0 && clock == mass);
                }
                counts.add("bounded_stopping_law_identities", 1);
            }
            if k == horizon + 1 {
                // No upper exit within this horizon: truncated first-return tails only.
                assert!(upper_exit == 0);
                for (i, l) in thresholds.iter().enumerate() {
                    for endpoint in 0..2 {
                        let p = return_tails[endpoint][i];
                        assert!(mul(mul(mul(4, p), p), *l) <= mul(mul(49, mass), mass));
                        for barrier in 1..=32i128 {
                            assert!(
                                frac(p, mass) <= frac(1, barrier) + frac(sub(mul(9, barrier), 8), mul(4, *l))
                            );
                            counts.add("finite_correction_tail_checks", 1);
                        }
                    }
                    let p = return_tails[2][i];
                    let bound = add(d, 6);
                    assert!(mul(mul(p, p), *l) <= mul(mul(mul(bound, bound), mass), mass));
                    counts.add("finite_return_separation_tail_checks", 1);
                }
            }
            rows.push(Row {
                separation: d,
                gap_boundary: k,
                horizon,
                truncated_clock_mean: rational(&frac(clock, mass)),
                each_correction_mean: rational(&frac(b1, mul(mass, mass))),
                each_stopped_slope_mean: rational(&frac(a1, mul(mass, mass))),
                upper_exit_mass: rational(&frac(upper_exit, mass)),
                unresolved_prefixes: live.len(),
            });
        }
    }
    Stopped {
        horizon,
        separations,
        barriers,
        rows,
        tail_scope: "Only returns completed by the finite horizon.",
    }
}

fn prescribed_cycle(d: i128) -> (i128, i128) {
    let mut desired: Vec<i128> = vec![0];
    let mut c = 0;
    if d % 2 != 0 {
        c = (3 * d + 1).div_euclid(2);
        while c % 2 == 0 {
            desired.push(0);
            c = c.div_euclid(2);
        }
        desired.push(1);
    }
    let n = i128::try_from(desired.len()).expect("fits");
    let (mut r, mut x, mut y, mut a, mut b) = (0i128, 0i128, d, 0i128, 0i128);
    for (h, parity) in desired.iter().enumerate() {
        let h = i128::try_from(h).expect("fits");
        let bit = (parity - (x & 1)).rem_euclid(2);
        r = add(r, mul(bit, pow2(h)));
        x = add(x, mul(bit, pow3(a)));
        y = add(y, mul(bit, pow3(b)));
        a += x & 1;
        b += y & 1;
        x = step(x);
        y = step(y);
        if h + 1 < n {
            assert!(a != b);
        }
    }
    assert!(a == b);
    let first = direct(r, n);
    assert!((first.0, first.1) == (x, a));
    let second = direct(add(r, d), n);
    assert!((second.0, second.1) == (y, b));
    let distance = (x - y).abs();
    assert!(distance < d && 4 * distance <= 3 * d);
    if d & 1 == 1 {
        assert!(distance == (c - 1).div_euclid(2) && 4 * distance <= 3 * d - 1);
    } else {
        assert!(distance == d.div_euclid(2));
    }
    (distance, n)
}

#[derive(Serialize)]
struct Descent {
    sample_count: usize,
    largest_start: i128,
    maximum_cycles_observed: i128,
    maximum_bits_observed: i128,
    maximum_cycle_bits_observed: i128,
    scope: &'static str,
}

fn descent_checks(counts: &mut Counter) -> Descent {
    let r = 400i128.pow(4);
    let mut starts: BTreeSet<i128> = (1..=4096).collect();
    starts.extend([r, r - 1, r - 2, r - 3]);
    for j in 1..36 {
        for d in [(1i128 << j) - 1, 1 << j, (1 << j) + 1] {
            if 0 < d && d <= r {
                starts.insert(d);
            }
        }
    }
    let (mut maximum_cycles, mut maximum_bits, mut maximum_cycle_bits) = (0i128, 0i128, 0i128);
    for &start in &starts {
        let (mut d, mut cycles, mut bits) = (start, 0i128, 0i128);
        while d != 0 {
            let (next, used) = prescribed_cycle(d);
            d = next;
            assert!(used <= 37);
            cycles += 1;
            bits += used;
            maximum_cycle_bits = maximum_cycle_bits.max(used);
            counts.add("direct_prescribed_return_cycles", 1);
        }
        assert!(cycles <= 140 && bits <= 5180);
        maximum_cycles = maximum_cycles.max(cycles);
        maximum_bits = maximum_bits.max(bits);
        counts.add("finite_prescribed_fusion_paths", 1);
    }
    Descent {
        sample_count: starts.len(),
        largest_start: *starts.last().unwrap(),
        maximum_cycles_observed: maximum_cycles,
        maximum_bits_observed: maximum_bits,
        maximum_cycle_bits_observed: maximum_cycle_bits,
        scope: "Finite replay; the all-separation descent and bit-count argument is written with kernel transition inputs.",
    }
}

#[derive(Serialize)]
struct ReturnCycleBound {
    coefficient: i128,
    power_of_two: i128,
}

#[derive(Serialize)]
struct Constants {
    correction_tail_coefficient: [i128; 2],
    adjacent_return_tail_coefficient: i128,
    quarter_moment_per_endpoint: [i128; 2],
    quarter_drift: ([i128; 2], i128),
    small_set_limit: i128,
    attempt_cycles: i128,
    attempt_bits: i128,
    return_cycle_bound: ReturnCycleBound,
    truncation_bound: &'static str,
}

fn constant_checks(counts: &mut Counter) -> Constants {
    let r = 400i128.pow(4);
    assert!(120i128.pow(4) < 2 * 101i128.pow(4));
    assert!(3 * 120i128.pow(4) < 2 * 133i128.pow(4));
    assert!(frac(101 + 133, 240) == frac(39, 40));
    assert!(frac(1, 1) + frac(7, 1) * frac(1, 4) / (frac(1, 1) - frac(2, 1) * frac(1, 4)) == frac(9, 2));
    assert!(frac(39, 40) * frac(400, 1) + frac(9, 1) == frac(399, 1));
    assert!(r == 25600000000 && r < 1 << 35);
    assert!((3 * ((1i128 << 35) - 1) + 1).div_euclid(2) < 1 << 36);
    assert!(frac(81, 256) < frac(1, 2));
    assert!(4 * 35 == 140 && 140 * 37 == 5180 && 140 + 400 == 540);
    counts.add("exact_drift_and_attempt_constant_checks", 9);
    for numerator in 16..=4096i128 {
        let s = frac(numerator, 16);
        let l = &s * &s;
        let k = i128::try_from(s.floor()).expect("fits") + 1;
        assert!(frac(1, k) + frac(9 * k - 8, 4) / &l <= frac(7, 2) / &s);
        for d in [1i128, 2, 31, r] {
            assert!(frac(1, k) + (frac(d, 1) + frac(9 * k - 8, 2)) / &l <= frac(d + 6, 1) / &s);
        }
        counts.add("rational_tail_bound_comparisons", 5);
    }
    for denominator in 3..101i128 {
        for numerator in 1..(denominator + 1) / 2 {
            let beta = frac(numerator, denominator);
            assert!(beta < frac(1, 2));
            assert!(
                frac(7, 1) + frac(7, 1) * &beta / (frac(1, 2) - &beta) == frac(7, 1) / (frac(1, 1) - frac(2, 1) * &beta)
            );
            counts.add("exact_truncation_constant_identities", 1);
        }
    }
    Constants {
        correction_tail_coefficient: [7, 2],
        adjacent_return_tail_coefficient: 7,
        quarter_moment_per_endpoint: [9, 2],
        quarter_drift: ([39, 40], 9),
        small_set_limit: r,
        attempt_cycles: 140,
        attempt_bits: 5180,
        return_cycle_bound: ReturnCycleBound { coefficient: 540, power_of_two: 5180 },
        truncation_bound: "7/(1-2*beta)*H^(beta-1/2), 0<=beta<1/2",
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
        .stderr(Stdio::inherit())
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
        if source == SOURCE {
            let roots = axiom_roots(&text);
            assert!(roots.len() == THEOREMS.len());
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnCorrectionMoments.{t}")).collect();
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
struct Replay {
    actual_affine_corrections: Correction,
    bounded_stopping_laws: Stopped,
    prescribed_descent: Descent,
    constants: Constants,
    counts: Counter,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 7],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 4],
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

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/return-correction-moments");
    fs::create_dir_all(&out).unwrap();
    let mut validated = Vec::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        validated.push((prior.to_string(), hashes.len()));
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-return-correction-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counter::new();
    let actual_affine_corrections = correction_checks(&mut counts);
    println!("Direct affine correction identities passed.");
    let bounded_stopping_laws = stopped_checks(&mut counts);
    println!("Exact bounded stopping laws and finite return tails passed.");
    let prescribed_descent = descent_checks(&mut counts);
    let constants = constant_checks(&mut counts);
    let replay = Replay {
        actual_affine_corrections,
        bounded_stopping_laws,
        prescribed_descent,
        constants,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend(
        [
            SELF_PATH,
            "docs/RETURN-CORRECTION-MOMENTS.md",
            "docs/COUNT-RETURN-CLOCK.md",
            "docs/COUNT-RETURN-CONTROL.md",
            "docs/RETURN-IMAGE-BOUNDS.md",
        ]
        .map(String::from),
    );
    files.extend(PRIOR.map(String::from));
    files.push("results/return-correction-moments/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(validated),
        kernel_scope: [
            "Actual affine numerator recurrence, residue lift, and two-child drift identity.",
            "All finite binary stopping trees: exact correction and slope identities, with denominators cleared, and clock bound.",
            "Named prior gap-boundary clock budget and exact quarter-power drift, descent-attempt, and bit constants.",
        ],
        written_scope: [
            "Unbounded boundary stopping via Fatou gives correction tail <=7/(2*sqrt(L)), uniformly in starting separation.",
            "First-return correction moments and summable cycle separation moments exist for every 0<beta<1/2.",
            "Returned separation from D has tail <=(D+6)/sqrt(L); adjacent case coefficient is 7.",
            "Quarter-power drift yields expected balanced-fusion cycle count <=540*2^5180.",
            "Return-image logarithmic moment region improves to beta+alpha<1/2.",
            "Haar L1 truncation error <=7/(1-2*beta)*H^(beta-1/2), including that endpoint rate, for 0<=beta<1/2.",
            "Earlier square-root fusion-clock and energy bounds can use the smaller cycle constant.",
        ],
        finite_scope: counts,
        floating_scope: "None in this verification.",
        external_scope: "No new external theorem. Earlier written gap-clock, fresh-prefix, and return-image arguments are reused.",
        not_proved: [
            "Moments at exponent 1/2 or above.",
            "An L^p bound with p>1 for the full returned-endpoint density.",
            "A uniform comparison for actual weighted progression gradients or a bounded actual-energy subsequence.",
            "Escape exclusion, exclusion of additional cycles, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: stopped correction inputs and exact finite replay; probability is written and Collatz remains unresolved.");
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
    fn direct_and_prescribed_cycle_agree_with_python() {
        assert_eq!(direct(3, 3), (4, 2, 8 * 4 - 9 * 3));
        assert_eq!(direct(0, 4), (0, 0, 0));
        assert_eq!(prescribed_cycle(1), (0, 3));
        assert_eq!(prescribed_cycle(6), (3, 1));
        assert_eq!(prescribed_cycle(255), (191, 2));
    }
}
