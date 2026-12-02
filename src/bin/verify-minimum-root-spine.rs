//! Audit of the actual minimum roots: the Lean builds of the twenty-two files of the spine
//! (the last, `lean/MinimumRootSpine.lean`, has fifty-two theorem roots that must depend on no
//! axiom beyond the three standard ones), and exact finite replays of the complete shell
//! census up to 65536, extra prefixes, the convergence witnesses up to 4096, and the exact
//! rational shell envelopes.
//!
//! Unfinished paths supply finite-prefix data only, never numerical global minima. It
//! reproduces the output of the Python script `verify_minimum_root_spine.py`.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-root-spine.rs";
const PRIOR: &str = "results/minimum-population-majorant/verification.json";
const SOURCES: [&str; 22] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean",
    "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean",
    "lean/BinaryImageEnergy.lean",
    "CollatzContradiction.lean",
    "lean/ClockedMinimum.lean",
    "lean/DensityCountermodel.lean",
    "lean/MinimumTailRigidity.lean",
    "lean/MinimumCapTransport.lean",
    "lean/CensoredProgressionTransport.lean",
    "lean/CutoffDescent.lean",
    "lean/MinimumLinearBoundary.lean",
    "lean/MinimumGreenKernel.lean",
    "lean/MinimumClockBarrier.lean",
    "lean/MinimumPopulationMajorant.lean",
    "lean/MinimumRootSpine.lean",
];
const THEOREMS: [&str; 52] = [
    "minimum_le_source", "minimum_suffix", "minimum_bellman", "minimum_self_iff", "minimum_even",
    "minimum_odd", "global_odd_cap", "self_minimum_odd", "self_minimum_mod16", "next_root_self",
    "next_root_ge", "next_root_upper", "next_root_fixed_iff", "step_not_zero_mod3",
    "iterate_not_zero_mod3", "next_root_not_zero_mod3", "step_cap_add", "step_cap_positive_iff",
    "step_cap_even", "orbit_caps_telescope", "root_self", "root_positive", "root_clock_attained",
    "root_clock_strict", "root_monotone", "root_fixed_eventual", "root_strict", "root_lower",
    "bounded_tail_iff_eventual", "bounded_caps_iff_eventual", "root_gt_one", "root_spacing",
    "root_growth", "root_upper", "root_successor_mod48", "aperiodic_caps_unbounded",
    "convergent_caps_zero", "finite_caps_telescope", "finite_caps_one", "global_caps_one",
    "one_cycle_iterate", "finite_caps_cycle", "high_self_count_weighted", "root_shell_le_prefix",
    "prefix_root_shell_integer", "prefix_root_shell_bound", "root_shell_bound", "rate_half_identity",
    "shell_tail_identity", "shell_tail_nonnegative", "shell_harmonic_with_tail",
    "shell_harmonic_bound",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// A big integer written as a plain JSON number.
#[derive(Clone)]
struct Num(BigUint);

impl Serialize for Num {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.to_string().parse::<serde_json::Number>().unwrap().serialize(serializer)
    }
}

/// A non-negative rational, reduced, like `Fraction`.
#[derive(Clone, PartialEq)]
struct Q {
    n: BigUint,
    d: BigUint,
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Q {
    fn new(n: BigUint, d: BigUint) -> Q {
        assert!(!d.is_zero());
        let g = gcd(n.clone(), d.clone());
        Q { n: n / &g, d: d / g }
    }
    fn of(n: u64, d: u64) -> Q {
        Q::new(big(n), big(d))
    }
    fn zero() -> Q {
        Q::of(0, 1)
    }
    fn add(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn scale(&self, k: u64) -> Q {
        Q::new(&self.n * k, self.d.clone())
    }
    fn div_int(&self, k: &BigUint) -> Q {
        Q::new(self.n.clone(), &self.d * k)
    }
    fn pow(&self, e: u64) -> Q {
        let e = u32::try_from(e).expect("exponent fits");
        Q { n: self.n.pow(e), d: self.d.pow(e) }
    }
    fn le(&self, o: &Q) -> bool {
        &self.n * &o.d <= &o.n * &self.d
    }
    fn pair(&self) -> [Num; 2] {
        [Num(self.n.clone()), Num(self.d.clone())]
    }
}

/// A counter whose keys keep the order of their first use, like `dict(Counter())`.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, key: &'static str, n: u64) {
        match self.0.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => *v = v.checked_add(n).expect("no overflow"),
            None => self.0.push((key, n)),
        }
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn ordinary_path(n: &BigUint, clock: u64) -> Vec<BigUint> {
    let mut path = vec![n.clone()];
    for _ in 0..clock {
        let x = path.last().unwrap();
        let next = if x.bit(0) { x * 3u32 + 1u32 } else { x >> 1usize };
        path.push(next);
    }
    path
}

/// Independent exact-clock replay, taking odd+even pairs together.
fn blocked_prefix(n: &BigUint, clock: u64, counts: &mut Counts) -> (BigUint, BigUint) {
    let mut value = n.clone();
    let mut minimum = n.clone();
    let mut remaining = clock;
    while remaining != 0 {
        if !value.bit(0) {
            value >>= 1usize;
            remaining -= 1;
            counts.add("independent_even_shortcut_steps", 1);
        } else if remaining == 1 {
            value = &value * 3u32 + 1u32;
            remaining = 0;
            counts.add("independent_final_odd_steps", 1);
        } else {
            value = (&value * 3u32 + 1u32) >> 1usize;
            remaining -= 2;
            counts.add("independent_odd_shortcut_pairs", 1);
        }
        if value < minimum {
            minimum = value.clone();
        }
    }
    (minimum, value)
}

/// Backward suffix minima versus a forward prefix minimum and endpoint.
fn finite_cap_data(path: &[BigUint], counts: &mut Counts) -> (BigUint, u64) {
    let mut suffix = vec![BigUint::zero(); path.len()];
    suffix[path.len() - 1] = path[path.len() - 1].clone();
    for i in (0..path.len() - 1).rev() {
        suffix[i] = path[i].clone().min(suffix[i + 1].clone());
    }
    let mut cap_total = BigUint::zero();
    let mut positive = 0;
    for i in 0..path.len() - 1 {
        assert!(suffix[i + 1] >= suffix[i]);
        let delta = &suffix[i + 1] - &suffix[i];
        let gap = if suffix[i + 1] > path[i] { &suffix[i + 1] - &path[i] } else { BigUint::zero() };
        assert!(delta == gap);
        if !delta.is_zero() {
            assert!(suffix[i] == path[i]);
            positive += 1;
        }
        if !path[i].bit(0) {
            assert!(delta.is_zero());
        }
        cap_total += delta;
        counts.add("finite_suffix_cap_edges", 1);
    }
    let minimum = path.iter().min().unwrap();
    assert!(suffix[0] == *minimum);
    assert!(cap_total == &path[path.len() - 1] - minimum);
    counts.add("finite_cap_telescope_checks", 1);
    (cap_total, positive)
}

#[derive(Serialize)]
struct ShellRow {
    shell: [u64; 2],
    ordinary_clock: u64,
    finite_no_descent_sources: u64,
    root_count_upper_bound: [Num; 2],
    weighted_prefix_root_count_through_shell: [Num; 2],
    sum_of_finite_orbit_caps: Num,
}

#[derive(Serialize)]
struct Shells {
    complete_source_interval: [u64; 2],
    clock_rule: &'static str,
    rows: Vec<ShellRow>,
    scope: &'static str,
}

fn shell_checks(counts: &mut Counts) -> Shells {
    let mut rows = Vec::new();
    let mut weighted_counts = Q::zero();
    let mut weighted_envelopes = Q::zero();
    for k in 0..16u64 {
        let clock = 2 * (k + 1);
        let mut roots = 0u64;
        let mut cap_sum = BigUint::zero();
        for n in (1u64 << k) + 1..=(1u64 << (k + 1)) {
            let n = big(n);
            let path = ordinary_path(&n, clock);
            counts.add("complete_shell_sources", 1);
            counts.add("complete_shell_ordinary_steps", clock);
            let (minimum, endpoint) = blocked_prefix(&n, clock, counts);
            assert!(minimum == *path.iter().min().unwrap() && endpoint == path[path.len() - 1]);
            counts.add("independent_exact_clock_comparisons", 1);
            if minimum == n {
                roots += 1;
            }
            let (cap, _) = finite_cap_data(&path, counts);
            cap_sum += cap;
        }
        let scale = big(120).pow(u32::try_from(k + 1).unwrap());
        let mass = big(232).pow(u32::try_from(k + 1).unwrap());
        assert!(&scale * 2u32 * roots <= &mass * 4u32 + &scale * (k + 1));
        let upper = Q::of(29, 15).pow(k + 1).scale(2).add(&Q::of(k + 1, 2));
        assert!(Q::of(roots, 1).le(&upper));
        weighted_counts = weighted_counts.add(&Q::new(big(roots), big(1u64 << k)));
        weighted_envelopes = weighted_envelopes.add(&upper.div_int(&big(1u64 << k)));
        let tail = Q::of(29, 30).pow(k + 1).scale(116).add(&Q::new(big(k + 3), big(1u64 << (k + 1))));
        assert!(weighted_counts.le(&weighted_envelopes));
        assert!(weighted_envelopes.add(&tail) == Q::of(118, 1));
        counts.add("prefix_root_shell_bounds", 1);
        counts.add("prefix_weighted_shell_budget_checks", 1);
        rows.push(ShellRow {
            shell: [(1u64 << k) + 1, 1u64 << (k + 1)],
            ordinary_clock: clock,
            finite_no_descent_sources: roots,
            root_count_upper_bound: upper.pair(),
            weighted_prefix_root_count_through_shell: weighted_counts.pair(),
            sum_of_finite_orbit_caps: Num(cap_sum),
        });
    }
    Shells {
        complete_source_interval: [2, 65536],
        clock_rule: "2*(k+1) on 2^k < n <= 2^(k+1)",
        rows,
        scope: "These are finite no-descent counts, which bound the unknown global root counts from above. Positive finite caps are not global cap values.",
    }
}

#[derive(Serialize)]
struct PrefixRow {
    source: Num,
    ordinary_clock: u64,
    prefix_minimum: Num,
    endpoint: Num,
    finite_cap_sum: Num,
    positive_finite_cap_edges: u64,
}

#[derive(Serialize)]
struct Prefixes {
    sources: Vec<Num>,
    clocks: [u64; 10],
    rows: Vec<PrefixRow>,
    scope: &'static str,
}

fn extra_prefix_checks(counts: &mut Counts) -> Prefixes {
    let starts: Vec<BigUint> = [1u64, 2, 3, 7, 27, 97, 837799, (1 << 31) - 1, (1 << 63) - 1].map(big).to_vec();
    let clocks = [0u64, 1, 2, 3, 6, 16, 32, 64, 128, 256];
    let mut rows = Vec::new();
    for n in &starts {
        for clock in clocks {
            let path = ordinary_path(n, clock);
            counts.add("extra_prefix_ordinary_steps", clock);
            let (minimum, endpoint) = blocked_prefix(n, clock, counts);
            assert!(minimum == *path.iter().min().unwrap() && endpoint == path[path.len() - 1]);
            counts.add("extra_prefix_comparisons", 1);
            let (cap, positive) = finite_cap_data(&path, counts);
            if n.is_one() {
                assert!(cap == big([0u64, 3, 1][usize::try_from(clock % 3).unwrap()]));
                counts.add("finite_cycle_cap_comparisons", 1);
            }
            let listed = [big(27), big((1 << 63) - 1)].contains(n);
            if (n.is_one() && clock <= 3) || (listed && [32, 128, 256].contains(&clock)) {
                rows.push(PrefixRow {
                    source: Num(n.clone()),
                    ordinary_clock: clock,
                    prefix_minimum: Num(minimum),
                    endpoint: Num(endpoint),
                    finite_cap_sum: Num(cap),
                    positive_finite_cap_edges: positive,
                });
            }
        }
    }
    assert!(finite_cap_data(&[big(1), big(4)], counts).0 == big(3));
    Prefixes {
        sources: starts.into_iter().map(Num).collect(),
        clocks,
        rows,
        scope: "Exact finite prefixes. A cap of three at source one, clock one, coexists with identically zero global caps.",
    }
}

#[derive(Serialize)]
struct Longest {
    source: u64,
    ordinary_steps: u64,
}

#[derive(Serialize)]
struct ConvRow {
    source: u64,
    first_arrival_at_one: u64,
    global_minimum: u64,
    eventual_cycle_period: u64,
}

#[derive(Serialize)]
struct Convergence {
    complete_source_interval: [u64; 2],
    fuel_per_source: u64,
    longest_first_arrival: Longest,
    rows: Vec<ConvRow>,
    scope: &'static str,
}

fn convergence_checks(counts: &mut Counts) -> Convergence {
    let mut rows = Vec::new();
    let mut longest = (0u64, 0u64);
    for n in 1..=4096u64 {
        let mut path = vec![big(n)];
        while !path.last().unwrap().is_one() {
            assert!(path.len() <= 10000);
            let x = path.last().unwrap();
            let next = if !x.bit(0) { x >> 1usize } else { x * 3u32 + 1u32 };
            path.push(next);
            counts.add("convergence_ordinary_steps", 1);
        }
        let steps = path.len() - 1;
        // A separate shortcut traversal reconstructs the exact ordinary path.
        let mut paired = vec![big(n)];
        while !paired.last().unwrap().is_one() {
            let x = paired.last().unwrap().clone();
            if x.bit(0) {
                let y = &x * 3u32 + 1u32;
                paired.push(y.clone());
                paired.push(y >> 1usize);
                counts.add("convergence_odd_shortcut_pairs", 1);
            } else {
                paired.push(x >> 1usize);
                counts.add("convergence_even_shortcut_steps", 1);
            }
        }
        assert!(paired == path);
        assert!(path.iter().all(|x| !x.is_zero()));
        counts.add("independent_convergence_path_comparisons", 1);
        counts.add("verified_convergent_sources", 1);
        // Arrival at one and positivity prove every suffix's global minimum.
        let mut witnessed = path.clone();
        witnessed.extend([big(4), big(2), big(1)]);
        let mut suffix = BigUint::one();
        for i in (0..=witnessed.len() - 2).rev() {
            let next_min = suffix.clone();
            suffix = witnessed[i].clone().min(suffix);
            assert!(suffix == next_min && next_min.is_one());
            counts.add("witnessed_zero_global_cap_edges", 1);
        }
        assert!(witnessed[steps].is_one() && witnessed[steps + 3].is_one());
        counts.add("explicit_eventual_cycle_witnesses", 1);
        let steps = u64::try_from(steps).unwrap();
        if steps > longest.1 {
            longest = (n, steps);
        }
        if [1, 2, 3, 7, 27, 97, 4096].contains(&n) {
            rows.push(ConvRow { source: n, first_arrival_at_one: steps, global_minimum: 1, eventual_cycle_period: 3 });
        }
    }
    Convergence {
        complete_source_interval: [1, 4096],
        fuel_per_source: 10000,
        longest_first_arrival: Longest { source: longest.0, ordinary_steps: longest.1 },
        rows,
        scope: "Independent Python convergence witnesses only, not kernel certificates for this interval. The first arrival supplies an attainment witness; it does not evaluate Lean's noncomputable chosen minimumClock.",
    }
}

#[derive(Serialize)]
struct Envelopes {
    consecutive_indices: [u64; 2],
    extra_indices: [u64; 3],
    scope: &'static str,
}

/// The envelope, tail and next tail of shell `k`.
fn envelope_terms(k: u64) -> (Q, Q, Q) {
    let envelope = Q::of(29, 15).pow(k + 1).scale(2).add(&Q::of(k + 1, 2));
    let tail = Q::of(29, 30).pow(k).scale(116).add(&Q::new(big(k + 2), BigUint::one() << k));
    let next_tail = Q::of(29, 30).pow(k + 1).scale(116).add(&Q::new(big(k + 3), BigUint::one() << (k + 1)));
    (envelope, tail, next_tail)
}

fn envelope_checks(counts: &mut Counts) -> Envelopes {
    let mut partial = Q::zero();
    for k in 0..257u64 {
        let (envelope, tail, next_tail) = envelope_terms(k);
        let share = envelope.div_int(&(BigUint::one() << k));
        assert!(share.add(&next_tail) == tail);
        assert!(partial.add(&tail) == Q::of(118, 1));
        assert!(partial.le(&Q::of(118, 1)));
        partial = partial.add(&share);
        counts.add("consecutive_shell_envelope_checks", 1);
    }
    for k in [512u64, 1024, 4096] {
        let (envelope, tail, next_tail) = envelope_terms(k);
        let share = envelope.div_int(&(BigUint::one() << k));
        assert!(share.add(&next_tail) == tail);
        assert!(next_tail.le(&tail) && tail.le(&Q::of(118, 1)));
        counts.add("large_index_envelope_checks", 1);
    }
    Envelopes {
        consecutive_indices: [0, 256],
        extra_indices: [512, 1024, 4096],
        scope: "Exact rational constants and finite envelope identities only, not source counts at these larger indices.",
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

/// The names in lines of the form `theorem name`, like `re.findall(r"^theorem (\w+)", .., re.M)`.
fn theorem_names(text: &str) -> BTreeSet<String> {
    text.split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect()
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
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        if stem == "MinimumRootSpine" {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            assert!(names == THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect());
            assert!(roots.len() == THEOREMS.len());
            let source_text = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect());
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: elapsed,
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
    status: &'static str,
    counts: Counts,
    finite_shells: Shells,
    extra_prefixes: Prefixes,
    convergence_witnesses: Convergence,
    envelopes: Envelopes,
}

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

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: &'static str,
    written_scope: [&'static str; 2],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).unwrap(), now.subsec_micros());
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

/// A fresh private directory named like `tempfile.TemporaryDirectory(prefix=...)` makes one.
fn temp_directory() -> PathBuf {
    let alphabet: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789_".chars().collect();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut seed = nanos ^ (u128::from(std::process::id()) << 64);
    let mut suffix = String::new();
    for _ in 0..8 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        suffix.push(alphabet[usize::try_from(seed >> 64).unwrap() % alphabet.len()]);
    }
    let directory = env::temp_dir().join(format!("collatz-minimum-root-spine-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-root-spine");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    let authenticated = hashes.len();
    println!("Authenticated prior manifest: {authenticated} hashes");
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let shells = shell_checks(&mut counts);
    println!("Complete finite shell census and independent exact-clock replay passed.");
    let prefixes = extra_prefix_checks(&mut counts);
    let convergents = convergence_checks(&mut counts);
    println!("Finite cap identities and explicit convergence witnesses passed.");
    let envelopes = envelope_checks(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        finite_shells: shells,
        extra_prefixes: prefixes,
        convergence_witnesses: convergents,
        envelopes,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(["docs/MINIMUM-ROOT-SPINE.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-root-spine/{n}")));
    let mut digests: Vec<(String, String)> = Vec::new();
    for f in &files {
        let d = digest(&root.join(f));
        match digests.iter_mut().find(|(k, _)| k == f) {
            Some(entry) => entry.1 = d,
            None => digests.push((f.clone(), d)),
        }
    }
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), authenticated)]),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Actual global minimum Bellman/parity transport; positive cap support and exact orbit telescoping; successive attained self-minima at strictly increasing ordinary clocks; their monotonicity, conditional spacing/growth/residues, and upper growth; bounded tail minima or cumulative caps iff eventual repetition; zero global caps for convergent sources; finite caps telescope to the terminal value; finite-prefix and actual-global root shell bounds; finite weighted shell budget at most 118.",
        written_scope: [
            "Partition and comparison convert the weighted shell bounds into the convergent reciprocal sum over all positive self-minimal integers, at most 119 including one.",
            "The root count has sublinear power growth with exponent log2(29/15).",
        ],
        external_dependency: "None. No novelty claim.",
        finite_scope_limit: "Finite no-descent counts overapproximate global root counts. Global minima equal to one are assigned only after an explicit convergence witness. No uncomputed global root, cap, or residual is assigned a numerical value.",
        not_proved: [
            "Bounded actual cap accumulation for every orbit, absence of nontrivial cycles, or exclusion of a nonrepeating orbit.",
            "A uniform subunit minimum-tail budget or an independently small actual positive residual.",
            "The full Collatz conjecture or a counterexample.",
        ],
        sha256: Ordered(digests),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
