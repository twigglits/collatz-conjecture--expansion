//! Finite exact inputs to the written deficit limiting-law argument: exact prefix, splice and
//! common-landing checks, maximal couplings with moment transport and glued five-link chains, and
//! enclosed deficit bands, after authenticating four prior records, with a fresh Lean build. No
//! analytic premise, limiting law or universal convergence is inferred. It reproduces the output of
//! the Python script `verify_deficit_limit_law.py`.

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
use prearrival_deficit_transfer::{Deficits, Enclosure, Ratio, ratio};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/deficit-limit-law";
const SELF_PATH: &str = "src/bin/verify-deficit-limit-law.rs";
const PREARRIVAL_PATH: &str = "src/prearrival_deficit_transfer.rs";
const SOURCE: &str = "lean/DeficitLimitLaw.lean";
const THEOREMS: [&str; 10] = [
    "deficit_append", "deficit_scaled", "deficit_splice", "deficit_range",
    "deficit_prefix_bound", "splice_increase_bound", "common_tail_bound",
    "shared_terminal_weight_bound", "deficit_chain", "clock_chain",
];
const PRIOR: [&str; 4] = [
    "results/prearrival-deficit-transfer/verification.json",
    "results/clocked-minimum/verification.json",
    "results/finite-path-packing/verification.json",
    "results/natural-density/verification.json",
];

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

fn count(n: usize) -> u64 {
    u64::try_from(n).expect("fits")
}

fn min_f(a: &Fraction, b: &Fraction) -> Fraction {
    if b < a { b.clone() } else { a.clone() }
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

/// `tempfile.TemporaryDirectory(prefix="collatz-deficit-law-")`.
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
    let path = env::temp_dir().join(format!("collatz-deficit-law-{suffix}"));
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

fn fresh_build() -> (String, Build) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let directory = temp_dir();
    let obj = directory.0.join("DeficitLimitLaw.olean");
    let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), SOURCE].map(String::from).to_vec();
    let start = Instant::now();
    // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
    let p = Command::new("sh")
        .args(["-c", "exec \"$@\" 2>&1", "sh"])
        .args(&command)
        .current_dir(ROOT)
        .env("LEAN_NUM_THREADS", "1")
        .output()
        .expect("could not start lean");
    let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
    let log = root(OUT_DIR).join("DeficitLimitLaw.log");
    fs::write(&log, &text).unwrap();
    let returncode = p.status.code().unwrap_or(-1);
    assert!(returncode == 0, "{text}");
    assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
    let roots = axiom_roots(&text);
    let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
    let expected: Vec<String> = THEOREMS.iter().map(|t| format!("DeficitLimitLaw.{t}")).collect();
    assert!(names == expected.iter().map(String::as_str).collect());
    assert!(roots.len() == THEOREMS.len());
    for (name, axioms) in &roots {
        for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
            assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
        }
    }
    let build = Build {
        source: SOURCE.to_string(),
        source_sha256: digest(&root(SOURCE)),
        command,
        returncode,
        fresh_build: true,
        native_computation_used: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
        log: format!("{OUT_DIR}/DeficitLimitLaw.log"),
        log_sha256: digest(&log),
        olean_sha256: digest(&obj),
    };
    drop(directory);
    println!("Ten finite rational kernel roots passed.");
    (version, build)
}

/// One odd passage record `(i, b, p)`: step index, odd landing value and weight.
struct Mark {
    i: usize,
    b: u64,
    p: Fraction,
}

/// `paths[n]` for `n` in `1..4096`, stored at index `n`.
type Paths = Vec<IndependentPath>;
/// `passages[H][n]` for the floors `H`, as `(H, marks)` with marks stored at index `n`.
type Passages = Vec<(u64, Vec<Mark>)>;

fn passage(passages: &Passages, h: u64) -> &Vec<Mark> {
    &passages.iter().find(|(k, _)| *k == h).expect("a floor").1
}

fn finite_paths(counts: &mut Counter) -> (Deficits, Paths, Passages) {
    let mut data = Deficits::new();
    let mut paths: Paths = Vec::new();
    // Index zero is a placeholder so that `paths[n]` is the path of `n`.
    paths.push(independent_path(&BigInt::one(), &mut Counter::new()));
    for n in 1u64..4096 {
        paths.push(independent_path(&big(n), counts));
    }
    for n in 1u64..4096 {
        let path = &paths[index(n)];
        assert!(data.get(&big(n), counts) == (path.t, path.d.clone()));
        let (mut a, mut loss_sum) = (Fraction::zero(), Fraction::zero());
        for (i, (x, p)) in path.values.iter().zip(&path.weights).enumerate() {
            let (t, d) = data.get(x, counts);
            let (fi_i, one_minus_p) = (fi(count(i)), Fraction::one() - p);
            assert!(path.t == count(i) + t);
            assert!(path.d == &a + p * &d + &one_minus_p * fi(t));
            assert!(path.d == &d + &a + &one_minus_p * (fi(t) - &d));
            assert!(!a.is_negative() && a <= &fi_i * &one_minus_p);
            let diff = &path.d - &d;
            assert!(!diff.is_negative() && diff <= &one_minus_p * fi(path.t));
            assert!(!one_minus_p.is_negative() && one_minus_p <= loss_sum);
            counts.add("exact_prefix_splice_and_increment_checks", 1);
            counts.add("exact_finite_product_loss_bounds", 1);
            if count(i) < path.t {
                a += &one_minus_p;
                if is_odd(x) {
                    loss_sum += Fraction::new(1, x * 3 + 1);
                }
            }
        }
        if 2 * n < 4096 {
            let other = &paths[index(2 * n)];
            assert!((&other.d, &other.p, other.t) == (&path.d, &path.p, path.t + 1));
            counts.add("exact_initial_halving_invariances", 1);
        }
    }

    let mut passages: Passages = Vec::new();
    for h in [1u64, 3, 7, 31, 127, 511] {
        let mut marks: Vec<Mark> = Vec::new();
        marks.push(Mark { i: 0, b: 0, p: Fraction::zero() });
        let mut groups: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        let floor = big(h);
        for n in 1u64..4096 {
            let path = &paths[index(n)];
            let i = path.values.iter().position(|x| is_odd(x) && *x <= floor).expect("an odd value below the floor");
            let (bv, p) = (&path.values[i], &path.weights[i]);
            let b = u64::try_from(bv).expect("fits");
            assert!(path.values[..i].iter().all(|x| x > bv));
            assert!(path.values[..i].iter().filter(|x| is_odd(x)).all(|x| *x > floor));
            let landing = &paths[index(b)];
            assert!(path.t == count(i) + landing.t);
            assert!(path.p == p * &landing.p);
            let diff = &path.d - &landing.d;
            assert!(!diff.is_negative() && diff <= (Fraction::one() - p) * fi(path.t));
            marks.push(Mark { i, b, p: p.clone() });
            groups.entry(b).or_default().push(n);
            counts.add("exact_odd_passage_record_checks", 1);
        }
        for sources in groups.values() {
            let m = sources[0];
            let (j, q) = (marks[index(m)].i, &marks[index(m)].p);
            for &n in sources {
                let (i, p) = (marks[index(n)].i, &marks[index(n)].p);
                let e = max_f(&(Fraction::one() - p), &(Fraction::one() - q));
                let (pn, pm) = (&paths[index(n)], &paths[index(m)]);
                assert!(pn.t + count(j) == pm.t + count(i));
                assert!((&pn.d - &pm.d).abs() <= &e * fi(pn.t.max(pm.t)));
                assert!((&pn.p - &pm.p).abs() <= e);
                counts.add("exact_common_landing_comparisons", 1);
            }
        }
        passages.push((h, marks));
    }
    // Earlier even values can lie below the floor, but above the odd landing.
    let mark = &passage(&passages, 31)[85];
    assert!((mark.i, mark.b) == (8, 1));
    assert!(paths[85].values[4] == big(16) && big(16) < big(31));
    println!("Exact prefixes and common odd landings passed.");
    (data, paths, passages)
}

/// Exact maximal coupling for power-of-two population sizes.
fn maximal_coupling(left: &[u64], right: &[u64], marks: &[Mark], counts: &mut Counter) -> (Vec<(u64, u64, Fraction)>, Fraction) {
    let denom = left.len().max(right.len());
    assert!(denom % left.len() == 0 && denom % right.len() == 0);
    let mut ll: BTreeMap<u64, Vec<(u64, usize)>> = BTreeMap::new();
    let mut rr: BTreeMap<u64, Vec<(u64, usize)>> = BTreeMap::new();
    for &n in left {
        ll.entry(marks[index(n)].b).or_default().push((n, denom / left.len()));
    }
    for &n in right {
        rr.entry(marks[index(n)].b).or_default().push((n, denom / right.len()));
    }
    let mut edges: Vec<(u64, u64, Fraction)> = Vec::new();
    let (mut unmatched_l, mut unmatched_r) = (Vec::new(), Vec::new());

    let mut matching = |mut a: Vec<(u64, usize)>, mut b: Vec<(u64, usize)>| {
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            let w = a[i].1.min(b[j].1);
            edges.push((a[i].0, b[j].0, Fraction::new(count(w), count(denom))));
            a[i].1 -= w;
            b[j].1 -= w;
            i += usize::from(a[i].1 == 0);
            j += usize::from(b[j].1 == 0);
        }
        (a[i..].to_vec(), b[j..].to_vec())
    };

    let mut p: BTreeMap<u64, u64> = BTreeMap::new();
    let mut q: BTreeMap<u64, u64> = BTreeMap::new();
    for &n in left {
        *p.entry(marks[index(n)].b).or_default() += 1;
    }
    for &n in right {
        *q.entry(marks[index(n)].b).or_default() += 1;
    }
    let keys: BTreeSet<u64> = p.keys().chain(q.keys()).copied().collect();
    for b in &keys {
        let (a, z) = matching(ll.get(b).cloned().unwrap_or_default(), rr.get(b).cloned().unwrap_or_default());
        unmatched_l.extend(a);
        unmatched_r.extend(z);
    }
    let (rest_l, rest_r) = matching(unmatched_l, unmatched_r);
    assert!(rest_l.is_empty() && rest_r.is_empty());
    let (mut lp, mut rp): (HashMap<u64, Fraction>, HashMap<u64, Fraction>) = (HashMap::new(), HashMap::new());
    for (n, m, w) in &edges {
        *lp.entry(*n).or_insert_with(Fraction::zero) += w;
        *rp.entry(*m).or_insert_with(Fraction::zero) += w;
    }
    let zero = Fraction::zero();
    assert!(left.iter().all(|n| *lp.get(n).unwrap_or(&zero) == Fraction::new(1, count(left.len()))));
    assert!(right.iter().all(|n| *rp.get(n).unwrap_or(&zero) == Fraction::new(1, count(right.len()))));
    let mut tv = Fraction::zero();
    for b in &keys {
        let (pb, qb) = (p.get(b).copied().unwrap_or(0), q.get(b).copied().unwrap_or(0));
        tv += (Fraction::new(pb, count(left.len())) - Fraction::new(qb, count(right.len()))).abs();
    }
    let tv = tv / fi(2);
    let mut bad = Fraction::zero();
    let mut total = Fraction::zero();
    for (n, m, w) in &edges {
        total += w;
        if marks[index(*n)].b != marks[index(*m)].b {
            bad += w;
        }
    }
    assert!(total == Fraction::one() && bad == tv);
    counts.add("exact_maximal_couplings_and_marginals", 1);
    (edges, tv)
}

#[derive(Serialize)]
struct CouplingRow {
    larger_odd_band: [u64; 2],
    smaller_odd_band: [u64; 2],
    floor: u64,
    landing_total_variation: Ratio,
    coupling_edges: usize,
    truncated_moment_checks: u64,
}

#[derive(Serialize)]
struct FiveLinkChain {
    source_count: u64,
    good: u64,
    bad: u64,
    base_minimum_clock: u64,
    failure_union_bound: Ratio,
}

#[derive(Serialize)]
struct Couplings {
    rows: Vec<CouplingRow>,
    five_link_chain: FiveLinkChain,
}

fn finite_couplings(paths: &Paths, passages: &Passages, counts: &mut Counter) -> Couplings {
    let mut rows = Vec::new();
    let mut maps: HashMap<u64, HashMap<u64, u64>> = HashMap::new();
    let (mut link_bounds, mut link_bad): (HashMap<u64, u64>, HashMap<u64, Fraction>) = (HashMap::new(), HashMap::new());
    for y in [128u64, 256, 512, 1024, 2048] {
        let z = y / 2;
        let left: Vec<u64> = (y + 1..2 * y).step_by(2).collect();
        let right: Vec<u64> = (z + 1..2 * z).step_by(2).collect();
        for h in [1u64, 3, 7, 31, 127] {
            let marks = passage(passages, h);
            let (edges, tv) = maximal_coupling(&left, &right, marks, counts);
            if h == 31 {
                assert!(edges.len() == left.len() && edges.iter().all(|(_, _, w)| *w == Fraction::new(1, count(left.len()))));
                maps.insert(y, edges.iter().map(|(n, m, _)| (*n, *m)).collect());
                link_bounds.insert(y, left.iter().chain(&right).map(|n| count(marks[index(*n)].i)).max().expect("nonempty"));
                link_bad.insert(y, tv.clone());
            }
            let mut checks = 0u64;
            for l in [0usize, 8, 32, 128] {
                let good: Vec<&(u64, u64, Fraction)> = edges
                    .iter()
                    .filter(|(n, m, _)| marks[index(*n)].b == marks[index(*m)].b && marks[index(*n)].i.max(marks[index(*m)].i) <= l)
                    .collect();
                let mut bad = Fraction::one();
                for (_, _, w) in &good {
                    bad -= w;
                }
                let slow_l = Fraction::new(count(left.iter().filter(|n| marks[index(**n)].i > l).count()), count(left.len()));
                let slow_r = Fraction::new(count(right.iter().filter(|n| marks[index(**n)].i > l).count()), count(right.len()));
                assert!(bad <= &tv + slow_l + slow_r);
                for r in [1u64, 2, 5, 8] {
                    let rf = fi(r);
                    let mean = |set: &[u64]| -> Fraction {
                        let mut s = Fraction::zero();
                        for n in set {
                            s += min_f(&paths[index(*n)].d, &rf);
                        }
                        s / fi(count(set.len()))
                    };
                    let lhs = (mean(&left) - mean(&right)).abs();
                    let mut rhs = &rf * &bad;
                    for (n, m, w) in &good {
                        let e = max_f(&(Fraction::one() - &marks[index(*n)].p), &(Fraction::one() - &marks[index(*m)].p));
                        let (pn, pm) = (&paths[index(*n)], &paths[index(*m)]);
                        let bound = e * fi(pn.t.max(pm.t));
                        assert!((&pn.d - &pm.d).abs() <= bound);
                        rhs += w * min_f(&rf, &bound);
                    }
                    assert!(lhs <= rhs);
                    checks += 1;
                    counts.add("exact_truncated_moment_transport_checks", 1);
                }
                counts.add("exact_coupled_clock_failure_union_bounds", 1);
            }
            rows.push(CouplingRow {
                larger_odd_band: [y, 2 * y],
                smaller_odd_band: [z, 2 * z],
                floor: h,
                landing_total_variation: ratio(&tv),
                coupling_edges: edges.len(),
                truncated_moment_checks: checks,
            });
        }
    }

    let tb = (65u64..128).step_by(2).map(|n| paths[index(n)].t).max().expect("nonempty");
    let (mut bad_chains, mut good_chains) = (0u64, 0u64);
    let ys = [2048u64, 1024, 512, 256, 128];
    let marks31 = passage(passages, 31);
    for n in (2049u64..4096).step_by(2) {
        let mut chain = vec![n];
        for y in ys {
            let next = maps[&y][chain.last().unwrap()];
            chain.push(next);
        }
        let good = chain.windows(2).all(|w| marks31[index(w[0])].b == marks31[index(w[1])].b);
        if !good {
            bad_chains += 1;
            continue;
        }
        let (mut budget, mut weights_budget) = (Fraction::zero(), Fraction::zero());
        for j in 0..ys.len() {
            let clock_bound = tb + ys[j..].iter().map(|v| link_bounds[v]).sum::<u64>();
            let (a, b) = (chain[j], chain[j + 1]);
            assert!(paths[index(a)].t <= clock_bound && paths[index(b)].t <= clock_bound);
            let e = max_f(&(Fraction::one() - &marks31[index(a)].p), &(Fraction::one() - &marks31[index(b)].p));
            budget += &e * fi(clock_bound);
            weights_budget += e;
        }
        let (first, last) = (&paths[index(chain[0])], &paths[index(*chain.last().unwrap())]);
        assert!((&first.d - &last.d).abs() <= budget);
        assert!((&first.p - &last.p).abs() <= weights_budget);
        good_chains += 1;
        counts.add("exact_glued_five_link_chain_bounds", 1);
    }
    let union: Fraction = link_bad.values().sum();
    assert!(Fraction::new(bad_chains, 1024) <= union);
    assert!(good_chains > 0);
    println!("Exact maximal couplings, moment transport and glued chains passed.");
    Couplings {
        rows,
        five_link_chain: FiveLinkChain {
            source_count: 1024,
            good: good_chains,
            bad: bad_chains,
            base_minimum_clock: tb,
            failure_union_bound: ratio(&union),
        },
    }
}

#[derive(Serialize)]
struct BandRow {
    level: u64,
    source_interval: [u64; 2],
    mean_deficit: Enclosure,
    mean_squared_deficit: Enclosure,
}

fn certified_bands(data: &mut Deficits, counts: &mut Counter) -> Vec<BandRow> {
    let mut rows = Vec::new();
    for k in 0u64..14 {
        let m = 1u64 << k;
        let (mut lo, mut hi, mut lo2, mut hi2) = (BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero());
        for n in m..2 * m {
            let (_, d) = data.get(&big(n), counts);
            let num = d.numerator() * precision();
            let (a, r) = (&num / d.denominator(), &num % d.denominator());
            lo += &a;
            hi += a + BigInt::from(u8::from(!r.is_zero()));
            let dd = &d * &d;
            let num = dd.numerator() * precision();
            let (a, r) = (&num / dd.denominator(), &num % dd.denominator());
            lo2 += &a;
            hi2 += a + BigInt::from(u8::from(!r.is_zero()));
            counts.add("exact_enclosed_band_deficits", 1);
        }
        let mb = big(m);
        assert!(!(&hi - &lo).is_negative() && &hi - &lo <= mb && !(&hi2 - &lo2).is_negative() && &hi2 - &lo2 <= mb);
        let scale = &mb * precision();
        rows.push(BandRow {
            level: k,
            source_interval: [m, 2 * m],
            mean_deficit: Enclosure {
                lower: ratio(&Fraction::new(lo, scale.clone())),
                upper: ratio(&Fraction::new(hi, scale.clone())),
            },
            mean_squared_deficit: Enclosure {
                lower: ratio(&Fraction::new(lo2, scale.clone())),
                upper: ratio(&Fraction::new(hi2, scale)),
            },
        });
    }
    println!("Fourteen exact enclosed deficit bands passed.");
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
    scope: &'static str,
    global_minimum_scope: &'static str,
    counts: &'a Counter,
    couplings: &'a Couplings,
    finite_bands: &'a Vec<BandRow>,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 3],
    analytic_dependencies: [&'static str; 4],
    external_scope: &'static str,
    floating_scope: &'static str,
    not_proved: [&'static str; 5],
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
    let (version, build) = fresh_build();
    let mut counts = Counter::new();
    let (mut data, paths, passages) = finite_paths(&mut counts);
    let couplings = finite_couplings(&paths, &passages, &mut counts);
    let bands = certified_bands(&mut data, &mut counts);
    let replay = Replay {
        scope: "Exact finite rational computations; all sampled trajectories independently reached one.",
        global_minimum_scope: "No unknown orbit minimum is inferred from finite fuel.",
        counts: &counts,
        couplings: &couplings,
        finite_bands: &bands,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = [
        SOURCE, SELF_PATH, PREARRIVAL_PATH,
        "docs/DEFICIT-LIMIT-LAW.md", "docs/PREARRIVAL-DEFICIT-TRANSFER.md",
        "docs/CLOCKED-MINIMUM.md", "docs/FINITE-PATH-PACKING.md",
        "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md",
    ]
    .map(String::from)
    .to_vec();
    files.extend(PRIOR.map(String::from));
    files.push("results/deficit-limit-law/replay.json".to_string());
    files.push(build.log.clone());
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds: vec![build],
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        kernel_scope: [
            "Rational finite-list deficit concatenation, scaling, range and prefix bounds.",
            "Nonnegative splice increments, common-tail and terminal-weight comparisons.",
            "Finite telescoping of deficit differences and clock inequalities.",
        ],
        written_scope: [
            "Joint limiting law of global minimum, deficit to first minimum, and terminal weight under uniform integer sampling.",
            "Uniform tightness on all integer bands; restriction to the known basin yields lifetime-deficit tightness.",
            "Uniform tightness of prearrival cost on pairs whose child 3n+2 is known to converge.",
        ],
        analytic_dependencies: [
            "Local WRITTEN natural first-passage stabilization; not a published natural-density theorem of Tao.",
            "Early marginal passage-clock bound from local valuation estimates.",
            "Local WRITTEN finite simple-path packing and its reciprocal tail bound.",
            "Finite-marginal gluing, geometric scale sums, tightness and weak convergence; these are written.",
        ],
        external_scope: "Tao arXiv:1909.03562v7 was reread as a primary source. No new external Lean build or source archive audit.",
        floating_scope: "None in verification decisions. A separate terminal floating scout below 2^26 is recorded only in the written note and memory.",
        not_proved: [
            "Kernel verification of the infinite analytic statements or their analytic premises.",
            "A uniform first moment, uniform integrability, pointwise bounded deficit or a numerical limiting mean.",
            "An effective bound on finite-population minimum clocks T_B.",
            "A mean bound for prearrival cost, the negative arrival advance, postarrival reversed drift, or criterion Q.",
            "Exclusion of escape or other cycles, or universal Collatz convergence.",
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
    fn a_maximal_coupling_of_two_small_bands() {
        // Odd values 9..15 and 5..7 with the marks of floor 31, whose landings are their own values
        // or smaller; the coupling must have total variation equal to the mass on mismatched landings.
        let mut counts = Counter::new();
        let (_, _, passages) = finite_paths(&mut counts);
        let marks = passage(&passages, 31);
        let left: Vec<u64> = (9u64..16).step_by(2).collect();
        let right: Vec<u64> = (5u64..8).step_by(2).collect();
        let (edges, tv) = maximal_coupling(&left, &right, marks, &mut counts);
        let total: Fraction = edges.iter().map(|(_, _, w)| w.clone()).sum();
        assert!(total == Fraction::one() && !tv.is_negative());
    }
}
