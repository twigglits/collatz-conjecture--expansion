//! Finite integer inputs for a written, externally dependent Cesaro result: exact residue
//! endpoint, positive-column preimage and first-hit weight identities for integer targets, marked
//! finite visit reconstructions, dyadic clock transport and harmonic tail identities, authentication
//! of prior records and of the neighbouring repository's source bundle, and a fresh Lean build of
//! four files with a nine-root axiom audit. The external clock and density limits are not locally
//! compiled or finite-tested. It reproduces the output of the Python script
//! `verify_integer_return_cesaro.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-integer-return-cesaro.rs";
const OUT_DIR: &str = "results/integer-return-cesaro";
const REVISION: &str = "a7275d5a73814d3d9a400c6fe6577de9542b03a3";
const SOURCES: [&str; 4] = [
    "CollatzAffine.lean", "CollatzPacking.lean", "lean/CoalescenceTail.lean",
    "lean/IntegerReturnCesaro.lean",
];
const THEOREMS: [&str; 9] = [
    "residue_endpoint_bound", "positive_column_iff", "column_quotient_unique", "source_residue",
    "source_bound", "bounded_hit_source", "balanced_persists_le", "nonfused_backwards",
    "nonfused_mask_lift",
];
const PRIOR: [&str; 2] = [
    "results/count-return-clock/verification.json",
    "results/two-coordinate-review/verification.json",
];
const EXTERNAL: [&str; 9] = [
    "WeightedSourcePeriodicMean.lean", "FirstHitWordWeights.lean",
    "ActualUnconditionalCanonicalTrace.lean", "FirstHitClockDensity.lean",
    "FirstHitClockConversion.lean", "ActualCycleWeights.lean", "ActualGreenSeries.lean",
    "ActualGreenDensityLimit.lean", "PeriodicMarkedFirstHitMeanFromSources.lean",
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn clone_dir() -> PathBuf {
    Path::new(ROOT).parent().unwrap().join("collatz-two-coordinate-obstruction")
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn fr(n: u64, d: u64) -> Fraction {
    Fraction::new(BigInt::from(n), BigInt::from(d))
}

fn big3(a: u32) -> BigInt {
    BigInt::from(3).pow(a)
}

fn step(n: u64) -> u64 {
    if n & 1 == 1 {
        n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") / 2
    } else {
        n / 2
    }
}

/// `path(n, depth)`: the states and the running counts of odd steps.
fn path(n: u64, depth: usize) -> (Vec<u64>, Vec<u32>) {
    let (mut states, mut counts) = (vec![n], vec![0u32]);
    for _ in 0..depth {
        let last = *states.last().unwrap();
        counts.push(counts.last().unwrap() + u32::from(last & 1 == 1));
        states.push(step(last));
    }
    (states, counts)
}

fn predecessors(depth: usize, target: u64) -> HashMap<u64, u32> {
    let mut layer = HashMap::from([(target, 0u32)]);
    for _ in 0..depth {
        let mut next: HashMap<u64, u32> = HashMap::new();
        for (&n, &a) in &layer {
            assert!(next.insert(2 * n, a).is_none());
            if n % 3 == 2 {
                let m = (2 * n - 1) / 3;
                assert!(m > 0 && m & 1 == 1 && step(m) == n);
                assert!(next.insert(m, a + 1).is_none());
            }
        }
        layer = next;
    }
    layer
}

#[derive(Serialize)]
struct MeanRow {
    #[serde(rename = "L")]
    l: usize,
    mean: String,
}

#[derive(Serialize)]
struct AverageRow {
    #[serde(rename = "H")]
    h: usize,
    return_occupation: String,
    return_time_average: String,
    full_time_average: String,
}

#[derive(Serialize)]
struct Diagnostic {
    target: u64,
    observed_period_through_cap: Option<usize>,
    rows: Vec<AverageRow>,
}

#[derive(Serialize)]
struct Finite {
    clock_cap: usize,
    target_cap: u64,
    counts: Counter,
    nonfusion_mask_means: Vec<MeanRow>,
    illustrative_finite_averages: Vec<Diagnostic>,
    asymptotic_scope: &'static str,
}

fn sum_of(items: &[Fraction]) -> Fraction {
    items.iter().sum()
}

fn finite_checks() -> Finite {
    let (h_cap, target_cap) = (12usize, 128u64);
    let mut counter = Counter::new();
    // rows[t]: (x, a, fused, selected) for each residue r.
    let mut rows: Vec<Vec<(u64, u32, bool, bool)>> = Vec::new();
    let mut masks: Vec<Vec<u64>> = Vec::new();
    for t in 0..=h_cap {
        let mut row = Vec::new();
        for r in 0..(1u64 << t) {
            let (xs, aa) = path(r, t);
            let (ys, bb) = path(r + 1, t);
            let (x, y, a, b) = (xs[t], ys[t], aa[t], bb[t]);
            assert!(BigInt::from(x) < big3(a));
            let fused = x == y && a == b;
            let selected = t > 0 && r % 2 == 0 && a == b && !fused;
            row.push((x, a, fused, selected));
            counter.add("residue_endpoint_bounds", 1);
        }
        masks.push(row.iter().map(|e| u64::from(!e.2)).collect());
        rows.push(row);
    }
    let mark_depths = [1usize, 2, 3, 4, 6, 8, 10, 12];
    let mut names: Vec<String> =
        ["all", "even", "multiples_three", "first_two_mod_five"].map(str::to_owned).to_vec();
    names.extend(mark_depths.iter().map(|l| format!("nonfused_{l}")));
    let mark = |k: usize, m: u64| -> u64 {
        match k {
            0 => 1,
            1 => u64::from(m % 2 == 0),
            2 => u64::from(m % 3 == 0),
            3 => u64::from(m % 5 < 2),
            _ => {
                let l = mark_depths[k - 4];
                masks[l][usize::try_from(m % (1 << l)).unwrap()]
            }
        }
    };
    let mut diagnostics = Vec::new();
    for n in 1..=target_cap {
        let mut first: HashMap<u64, (usize, Fraction)> = HashMap::new();
        let mut visit: Vec<Vec<Fraction>> = vec![Vec::new(); names.len()];
        let mut first_by_clock: Vec<Vec<Fraction>> = vec![Vec::new(); names.len()];
        let mut selected_by_clock: Vec<Fraction> = Vec::new();
        for t in 0..=h_cap {
            let inv = predecessors(t, n);
            let mut columns: HashMap<u64, u32> = HashMap::new();
            let mut selected_mass = BigInt::from(0);
            for (r, &(x, a, _, selected)) in rows[t].iter().enumerate() {
                let r = u64::try_from(r).unwrap();
                let big_a = 3u64.checked_pow(a).expect("no overflow");
                if n % big_a != x {
                    continue;
                }
                let q = n / big_a;
                let m = (1u64 << t) * q + r;
                assert!(m > 0 && m <= (1u64 << t) * n && m % (1u64 << t) == r);
                assert!(x + big_a * q == n && !columns.contains_key(&m));
                let (xx, ac) = path(m, t);
                let (yy, bc) = path(m + 1, t);
                assert!(xx[t] == n && ac[t] == a);
                let actual_selected = t > 0 && m % 2 == 0 && ac[t] == bc[t] && xx[t] != yy[t];
                assert!(selected == actual_selected);
                columns.insert(m, a);
                counter.add("positive_column_preimages", 1);
                for &l in &mark_depths {
                    if l <= t {
                        let actual_mask = u64::from(!(xx[l] == yy[l] && ac[l] == bc[l]));
                        let modulus = 1u64 << l;
                        assert!(actual_mask == masks[l][usize::try_from(r % modulus).unwrap()]);
                        assert!(actual_mask == masks[l][usize::try_from(m % modulus).unwrap()]);
                        assert!(!selected || actual_mask == 1);
                        counter.add("lifted_nonfusion_and_selection_checks", 1);
                    }
                }
                if selected {
                    selected_mass += big3(a);
                }
                if !first.contains_key(&m) {
                    let tau = xx.iter().position(|&v| v == n).expect("n is on the path");
                    assert!(tau == t);
                    let mut weight = Fraction::one();
                    for &v in &xx[..tau] {
                        if v & 1 == 1 {
                            weight *= fr(3 * v, 3 * v + 1);
                        }
                    }
                    let lam = Fraction::new(big3(ac[tau]), BigInt::from(1u64 << tau));
                    assert!(lam == Fraction::from(i64::try_from(n).unwrap()) * &weight / fr(m, 1));
                    assert!(weight > Fraction::zero() && weight <= Fraction::one());
                    first.insert(m, (tau, lam));
                    counter.add("exact_first_hit_weight_identities", 1);
                }
            }
            assert!(columns == inv);
            counter.add("complete_residue_inverse_bijections", 1);
            let denominator = BigInt::from(1u64 << t);
            selected_by_clock.push(Fraction::new(selected_mass.clone(), denominator.clone()));
            for k in 0..names.len() {
                let numerator: BigInt = inv.iter().map(|(&m, &a)| big3(a) * mark(k, m)).sum();
                visit[k].push(Fraction::new(numerator.clone(), denominator.clone()));
                let mut total = Fraction::zero();
                for (&m, (tau, lam)) in &first {
                    if *tau == t {
                        total += lam * Fraction::from(i64::try_from(mark(k, m)).unwrap());
                    }
                }
                first_by_clock[k].push(total);
                if let Some(depth) = names[k].strip_prefix("nonfused_") {
                    if depth.parse::<usize>().unwrap() <= t {
                        assert!(selected_mass <= numerator);
                        counter.add("marked_integer_selection_inequalities", 1);
                    }
                }
            }
        }

        let (nx, na) = path(n, h_cap);
        let observed_period = (1..=h_cap).find(|&t| nx[t] == n);
        let mut rho = Fraction::zero();
        if let Some(p) = observed_period {
            rho = Fraction::new(big3(na[p]), BigInt::from(1u64 << p));
            assert!(rho > Fraction::zero() && rho < Fraction::one());
            counter.add("actual_periodic_targets_checked", 1);
        }
        for k in 0..names.len() {
            for h in 0..=h_cap {
                let cumulative = sum_of(&visit[k][..=h]);
                let rhs = match observed_period {
                    // This only excludes repeat visits through this finite h.
                    None => sum_of(&first_by_clock[k][..=h]),
                    Some(p) => {
                        let mut total = Fraction::zero();
                        for j in 0..=(h / p) {
                            let j_exp = i64::try_from(j).unwrap();
                            total += rho.pow(j_exp) * sum_of(&first_by_clock[k][..=(h - j * p)]);
                        }
                        total
                    }
                };
                assert!(cumulative == rhs);
                counter.add("marked_finite_visit_reconstructions", 1);
            }
        }
        if [1u64, 2, 3, 5, 27, 97, 128].contains(&n) {
            diagnostics.push(Diagnostic {
                target: n,
                observed_period_through_cap: observed_period,
                rows: [4usize, 8, 12]
                    .iter()
                    .map(|&h| {
                        let divisor = Fraction::from(i64::try_from(h).unwrap());
                        AverageRow {
                            h,
                            return_occupation: sum_of(&selected_by_clock[..=h]).to_string(),
                            return_time_average: (sum_of(&selected_by_clock[..=h]) / &divisor)
                                .to_string(),
                            full_time_average: (sum_of(&visit[0][..=h]) / &divisor).to_string(),
                        }
                    })
                    .collect(),
            });
        }
    }

    // The valuation-layer clock transport is exact where the finite initial halving exception is
    // absent; no asymptotic clock estimate is tested.
    for q in (1u64..258).step_by(2) {
        let (xs, counts) = path(q, 32);
        let distinct: BTreeSet<u64> = xs.iter().copied().collect();
        for n in distinct {
            if !(0 < n && n < q) {
                continue;
            }
            let tau = xs.iter().position(|&v| v == n).unwrap();
            for ell in 0..7usize {
                let (xx, aa) = path((1u64 << ell) * q, tau + ell);
                assert!(xx.iter().position(|&v| v == n) == Some(ell + tau) && aa[tau + ell] == counts[tau]);
                counter.add("dyadic_first_hit_clock_transports", 1);
            }
        }
    }
    let mut harmonic = vec![Fraction::zero()];
    for x in 1..258u64 {
        let next = harmonic.last().unwrap() + fr(1, x);
        harmonic.push(next);
    }
    for j in 0..9u32 {
        for x in 0..258u64 {
            let mut lhs = Fraction::zero();
            let mut m = 1u64 << j;
            while m <= x {
                lhs += fr(1, m);
                m += 1 << j;
            }
            assert!(lhs == fr(1, 1 << j) * &harmonic[usize::try_from(x >> j).unwrap()]);
            counter.add("exact_dyadic_harmonic_tail_identities", 1);
        }
    }
    Finite {
        clock_cap: h_cap,
        target_cap,
        counts: counter,
        nonfusion_mask_means: (0..=h_cap)
            .map(|l| MeanRow {
                l,
                mean: Fraction::new(BigInt::from(masks[l].iter().sum::<u64>()), BigInt::from(1u64 << l))
                    .to_string(),
            })
            .collect(),
        illustrative_finite_averages: diagnostics,
        asymptotic_scope: "None: finite averages are diagnostics, not evidence certifying a limit or rate.",
    }
}

#[derive(Serialize)]
struct External {
    revision: String,
    worktree_clean: bool,
    locally_recompiled: bool,
    source_sha256: OrderedMap<String>,
    source_inventory_sha256: String,
}

fn git_output(args: &[&str]) -> String {
    let out = Command::new("git").args(args).current_dir(clone_dir()).output().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

fn authenticate() -> (OrderedMap<usize>, External) {
    let mut prior = OrderedMap::new();
    for name in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(name)).unwrap()).unwrap();
        assert!(["pass", "passed"].contains(&record["status"].as_str().unwrap().to_lowercase().as_str()));
        let hashes = record.get("sha256").or_else(|| record.get("local_sha256")).unwrap();
        let hashes = hashes.as_object().unwrap();
        for (file, expected) in hashes {
            assert!(*expected == digest(&root(file)).as_str(), "{name} {file}");
        }
        prior.insert(name, hashes.len());
    }
    let revision = git_output(&["rev-parse", "HEAD"]).trim().to_owned();
    assert!(revision == REVISION);
    assert!(git_output(&["status", "--porcelain=v1"]).is_empty());
    let clone = clone_dir();
    let bundle = clone.join("formal-stationary-envelope");
    let manifest: Value =
        serde_json::from_str(&fs::read_to_string(bundle.join("source-manifest.json")).unwrap()).unwrap();
    let inventory = manifest["modules"].as_object().unwrap();
    let mut external = OrderedMap::new();
    for name in EXTERNAL {
        let stem = name.strip_suffix(".lean").unwrap();
        let entry = inventory.get(stem).expect("module in inventory");
        let source = match entry.get("source") {
            Some(s) => s.as_str().unwrap().to_owned(),
            None => format!("source/{name}"),
        };
        let expected = entry.get("sha256").or_else(|| entry.get("source_sha256"));
        let expected = expected.and_then(Value::as_str).expect("recorded digest");
        assert!(digest(&bundle.join(&source)) == expected, "{name}");
        external.insert(&format!("formal-stationary-envelope/{source}"), expected.to_owned());
    }
    let external = External {
        revision,
        worktree_clean: true,
        locally_recompiled: false,
        source_sha256: external,
        source_inventory_sha256: digest(&bundle.join("source-manifest.json")),
    };
    (prior, external)
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-integer-return-')`.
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
    let path = env::temp_dir().join(format!("collatz-integer-return-{suffix}"));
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

fn stem(source: &str) -> &str {
    Path::new(source).file_stem().unwrap().to_str().unwrap()
}

fn build_lean() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n").trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let obj = directory.0.join(format!("{}.olean", stem(source)));
        let log = root(OUT_DIR).join(format!("{}.log", stem(source)));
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
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_blocks(&text);
            assert!(roots.len() == THEOREMS.len());
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("IntegerReturnCesaro.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (name, axioms) in &roots {
                assert!(
                    axioms
                        .split(',')
                        .map(str::trim)
                        .filter(|a| !a.is_empty())
                        .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)),
                    "{name}"
                );
            }
        }
        let source_sha256 = digest(&root(source));
        // `round(seconds, 3)`.
        let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
        builds.push(Build {
            source: source.to_owned(),
            source_sha256,
            command,
            returncode: 0,
            elapsed_seconds: PyFloat(elapsed),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{}.log", stem(source)),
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
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    external_dependencies: External,
    kernel_scope: [&'static str; 2],
    finite_scope: Counter,
    floating_scope: &'static str,
    written_external_scope: [&'static str; 3],
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_checks: &'a Counter,
    analytic_proof: &'static str,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let (prior, external) = authenticate();
    let (version, builds) = build_lean();
    let finite = finite_checks();
    fs::write(out.join("replay.json"), pretty(&finite) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.map(str::to_owned).to_vec();
    files.push(SELF_PATH.to_owned());
    files.push("docs/INTEGER-RETURN-CESARO.md".to_owned());
    files.extend(PRIOR.map(str::to_owned));
    files.push("results/integer-return-cesaro/replay.json".to_owned());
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
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: prior,
        external_dependencies: external,
        kernel_scope: [
            "Exact positive-column preimages, uniqueness and source cutoff.",
            "Persistence of balanced fusion, backward nonfusion and periodic masks.",
        ],
        finite_scope: finite.counts.clone(),
        floating_scope: "None in verification decisions.",
        written_external_scope: [
            "Full-source first-hit elapsed clock obtained from the external odd-source clock.",
            "Periodic marked physical-time first-hit and all-visit Cesaro limits.",
            "K*_(0,H)(n)/H tends to zero at each fixed positive integer.",
        ],
        not_proved: [
            "Finite K*_0 at each integer or pointwise decay of individual kappa_t.",
            "Uniformity on growing target intervals or periods, or a convergence rate.",
            "Actual-gradient bounds, temporal criterion Q, exclusion of escape or other cycles, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: "passed",
            kernel_roots: THEOREMS.len(),
            finite_checks: &finite.counts,
            analytic_proof: "Written; external dependencies not locally replayed.",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_helpers_agree_with_the_definitions() {
        assert_eq!((step(7), step(8)), (11, 4));
        let (states, counts) = path(3, 3);
        assert_eq!((states, counts), (vec![3, 5, 8, 4], vec![0, 1, 2, 2]));
        let layer = predecessors(2, 1);
        assert_eq!(layer.len(), 2);
        let text = "'A.b' depends on axioms: [propext]\n'A.c' does not depend on any axioms\n";
        assert_eq!(axiom_blocks(text), vec![("A.b".into(), "propext".into()), ("A.c".into(), String::new())]);
    }
}
