//! Exact returned-gradient inputs for the written Orlicz obstruction: the Lean builds of the
//! eleven files behind it, the checks of two earlier records, the exact family and source
//! transport checks, one complete small interval, and the large integer certificates.
//!
//! Exponential growth, Luxemburg norms and convex conjugates remain written. No floating
//! arithmetic is used in verification decisions. It replaced
//! `verify_gradient_orlicz_obstruction.py` and produces the same output.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Number;
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-gradient-orlicz-obstruction.rs";
const SOURCE: &str = "lean/GradientOrliczObstruction.lean";
const SOURCES: [&str; 11] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean",
    "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean",
    "lean/ReturnOccupationDensity.lean",
    SOURCE,
];
const PRIOR: [&str; 2] = [
    "results/return-occupation-density/verification.json",
    "results/reversal-persistence/verification.json",
];
const THEOREMS: [&str; 8] = [
    "image_scale_mod_nine",
    "family_image_location",
    "returned_scale_identity",
    "returned_parent_half",
    "returned_child_ceiling",
    "gap_cross_product",
    "squared_gap_cross_product",
    "quadratic_exponential_witness",
];

/// A big integer written as a JSON number.
struct N(BigInt);

impl Serialize for N {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: Number = serde_json::from_str(&self.0.to_string()).unwrap();
        number.serialize(serializer)
    }
}

fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

/// An exact rational number in lowest terms with a positive denominator, like `Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Q {
    n: BigInt,
    d: BigInt,
}

impl Q {
    fn new(n: BigInt, d: BigInt) -> Q {
        assert!(!d.is_zero(), "zero denominator");
        let (n, d) = if d < BigInt::zero() { (-n, -d) } else { (n, d) };
        let g = gcd(n.clone(), d.clone());
        let g = if g.is_zero() { BigInt::one() } else { g };
        let g = if g < BigInt::zero() { -g } else { g };
        Q { n: n / &g, d: d / g }
    }
    fn int(n: i64) -> Q {
        Q { n: BigInt::from(n), d: BigInt::one() }
    }
    fn frac(n: i64, d: i64) -> Q {
        Q::new(BigInt::from(n), BigInt::from(d))
    }
    fn ratio(n: &BigUint, d: &BigUint) -> Q {
        Q::new(BigInt::from(n.clone()), BigInt::from(d.clone()))
    }
    fn add(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn div_int(&self, k: u64) -> Q {
        Q::new(self.n.clone(), &self.d * BigInt::from(k))
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        (&self.n * &o.d).cmp(&(&o.n * &self.d))
    }
}

fn rational(x: &Q) -> [N; 2] {
    [N(x.n.clone()), N(x.d.clone())]
}

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow2(k: u64) -> BigUint {
    BigUint::one() << k
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).unwrap())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

#[derive(Serialize)]
struct Enclosure {
    lower: [N; 2],
    upper: [N; 2],
}

fn enclosure(x: &Q) -> Enclosure {
    let scale = BigInt::one() << 64usize;
    let lower = &x.n * &scale / &x.d;
    let (lo, hi) = (Q::new(lower.clone(), scale.clone()), Q::new(lower + 1, scale));
    assert!(lo <= *x && *x < hi);
    Enclosure { lower: rational(&lo), upper: rational(&hi) }
}

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1usize } else { n >> 1usize }
}

fn direct(n: &BigUint, clock: u64) -> (BigUint, u64) {
    let (mut n, mut count) = (n.clone(), 0);
    for _ in 0..clock {
        count += u64::from(n.bit(0));
        n = step(&n);
    }
    (n, count)
}

#[derive(Serialize, Clone, Default)]
struct Counts {
    exact_family_image_and_first_return_checks: u64,
    independent_original_source_transport_checks: u64,
    exact_returned_gradient_offsets: u64,
    complete_small_interval_gradients: u64,
    complete_small_progression_gradients: u64,
    large_quadratic_exponential_integer_certificates: u64,
    elementary_exponential_constant_checks: u64,
}

#[derive(Serialize)]
struct FamilyRow {
    m: u64,
    image_length_binary_bits: u64,
    window_length: u64,
    gradient_sum_lower: [N; 2],
    #[serde(rename = "quadratic_Luxemburg_norm_squared_lower")]
    norm_squared_lower: [N; 2],
    scope: &'static str,
}

fn family_checks(counts: &mut Counts) -> Vec<FamilyRow> {
    let mut rows = Vec::new();
    let parameters: Vec<u64> = (0..17).chain([24, 32, 48, 64]).collect();
    for m in parameters {
        let big_q = pow2(12 * m + 6);
        let big_m = &big_q * 9u32;
        let q = (&big_q / 9u32) * 16u32 + 1u32;
        let (x, y, source) = (&big_q * 16u32 + 1u32, &big_q * 16u32, &q * 64u32 + 48u32);
        let (level, clock) = (12 * m + 11, 12 * m + 12);
        assert!((&big_q % 9u32).is_one() && big_q <= q && q < &big_q * 2u32);
        assert!(x == &q * 9u32 + 8u32 && &big_m + 8u32 <= x && x < &big_m * 2u32 + 8u32);
        assert!(source == (pow(64, 2 * m + 2) - 1u32) * 16u32 / 9u32);
        assert!(direct(&source, 6) == (x.clone(), 2));
        assert!(direct(&(&source + 1u32), 6) == (y.clone(), 2));
        for t in 1..6 {
            assert!(direct(&source, t).1 != direct(&(&source + 1u32), t).1);
        }
        counts.exact_family_image_and_first_return_checks += 1;
        let (mut xx, mut a) = direct(&x, clock);
        let (mut yy, mut b) = direct(&y, clock);
        let mut smallest_gap: Option<Q> = None;
        for h in 0..6 * m + 2 {
            let t = clock + h;
            let p = Q::ratio(&(&big_m * pow(3, a)), &(pow2(t) * &xx));
            let bb = Q::ratio(&(&big_m * pow(3, b)), &(pow2(t) * &yy));
            assert!(&big_m * pow2(h + 6) == pow2(t) * 9u32);
            assert!(pow2(h + 5) * &xx <= pow(3, a) * 9u32);
            assert!(pow(3, b) <= pow2(h) * &yy * 3u32);
            assert!(p >= Q::frac(1, 2) && bb <= Q::frac(27, 64));
            let gap = p.sub(&bb);
            assert!(gap >= Q::frac(5, 64) && gap.mul(&gap) >= Q::frac(25, 4096));
            let (pn, u, z, v) = (&p.n, &p.d, &bb.n, &bb.d);
            let diff = pn * v - z * u;
            assert!(BigInt::from(5) * u * v <= BigInt::from(64) * &diff);
            let uv = u * v;
            assert!(BigInt::from(25) * &uv * &uv <= BigInt::from(4096) * &diff * &diff);
            smallest_gap = Some(match smallest_gap {
                None => gap,
                Some(s) => if gap < s { gap } else { s },
            });
            if h == 0 || h == 6 * m + 1 {
                let half = &source / 2u32;
                let (parent, parent_count) = direct(&half, level + 6 + h);
                let (child, child_count) = direct(&(&half * 3u32 + 2u32), level + 6 + h);
                assert!(p == Q::ratio(&pow(3, parent_count), &(pow2(6 + h) * &parent)));
                assert!(bb == Q::ratio(&pow(3, child_count + 1), &(pow2(6 + h) * &child)));
                counts.independent_original_source_transport_checks += 2;
            }
            counts.exact_returned_gradient_offsets += 1;
            a += u64::from(xx.bit(0));
            b += u64::from(yy.bit(0));
            xx = step(&xx);
            yy = step(&yy);
        }
        let lower = Q::int(25 * (6 * m + 2) as i64).div_int(4096);
        let smallest_gap = smallest_gap.unwrap();
        assert!(Q::int(6 * m as i64 + 2).mul(&smallest_gap.mul(&smallest_gap)) >= lower);
        rows.push(FamilyRow {
            m,
            image_length_binary_bits: big_m.bits(),
            window_length: 6 * m + 2,
            gradient_sum_lower: rational(&lower),
            norm_squared_lower: rational(&lower.mul(&lower).div_int(12 * m + 10)),
            scope: "Exact pointwise gradient bounds; logarithmic norm interpretation is written.",
        });
    }
    rows
}

fn gradient(n: &BigUint, big_m: u64, first: u64, length: u64) -> Q {
    let (mut x, mut a) = direct(n, first);
    let (mut y, mut b) = direct(&(n - 1u32), first);
    let mut value = Q::int(0);
    for h in 0..length {
        let p = Q::ratio(&(big(big_m) * pow(3, a)), &(pow2(first + h) * &x));
        let bb = Q::ratio(&(big(big_m) * pow(3, b)), &(pow2(first + h) * &y));
        let difference = p.sub(&bb);
        value = value.add(&difference.mul(&difference));
        a += u64::from(x.bit(0));
        b += u64::from(y.bit(0));
        x = step(&x);
        y = step(&y);
    }
    value
}

#[derive(Serialize)]
struct SmallInterval {
    m: u64,
    interval: [u64; 2],
    progression_length: u64,
    witness: u64,
    witness_gradient_sum: [N; 2],
    interval_mean_enclosure: Enclosure,
    progression_mean_enclosure: Enclosure,
    scope: &'static str,
}

fn small_interval_check(counts: &mut Counts) -> SmallInterval {
    let (m, big_q, big_m) = (0u64, 64u64, 576u64);
    let (start, length, first) = (big_m + 8, 2, 12);
    let values: Vec<Q> = (start..start + big_m).map(|n| gradient(&big(n), big_m, first, length)).collect();
    let progression: Vec<u64> = (big_q..2 * big_q).map(|q| 9 * q + 8).collect();
    assert!(progression == (start..start + big_m).filter(|x| x % 9 == 8).collect::<Vec<_>>());
    let witness = 16 * big_q + 1;
    assert!(values[(witness - start) as usize] >= Q::frac(50, 4096));
    let selected: Vec<&Q> = progression.iter().map(|&x| &values[(x - start) as usize]).collect();
    let sum = |it: Vec<Q>| it.iter().fold(Q::int(0), |s, v| s.add(v));
    let interval_mean = sum(values.clone()).div_int(big_m);
    let progression_mean = sum(selected.iter().map(|&v| v.clone()).collect()).div_int(big_q);
    let column_pairing = sum(
        (start..start + big_m)
            .filter(|x| x % 9 == 8)
            .map(|x| Q::int(9).mul(&values[(x - start) as usize]))
            .collect(),
    )
    .div_int(big_m);
    assert!(column_pairing == progression_mean);
    counts.complete_small_interval_gradients += values.len() as u64;
    counts.complete_small_progression_gradients += selected.len() as u64;
    SmallInterval {
        m,
        interval: [start, start + big_m],
        progression_length: big_q,
        witness,
        witness_gradient_sum: rational(&values[(witness - start) as usize]),
        interval_mean_enclosure: enclosure(&interval_mean),
        progression_mean_enclosure: enclosure(&progression_mean),
        scope: "One finite interval only; no extrapolation to bounded or unbounded ordinary means.",
    }
}

#[derive(Serialize)]
struct ExponentialRow {
    m: u64,
    scale: u64,
    power: u64,
    written_log_average_lower: u64,
    scope: &'static str,
}

fn exponential_arithmetic(counts: &mut Counts) -> Vec<ExponentialRow> {
    let mut rows = Vec::new();
    for c in [1u64, 2, 4, 8, 16] {
        let m = 16384 * c * c;
        let numerator = big(25 * (6 * m + 2));
        let target = big(12 * m + 9 + 100000 * c * c);
        assert!(&numerator * &numerator > big(4096 * c) * big(4096 * c) * target);
        counts.large_quadratic_exponential_integer_certificates += 1;
        rows.push(ExponentialRow {
            m,
            scale: c,
            power: 2,
            written_log_average_lower: 100000 * c * c,
            scope: "Integer comparison plus general family theorem; no orbit enumeration at this size.",
        });
    }
    let nine = Q::int(9);
    assert!(Q::int(1).add(&Q::int(3)).add(&Q::frac(9, 2)).add(&Q::frac(27, 6)) > nine);
    assert!(Q::int(1).add(&Q::int(1)).add(&Q::frac(1, 2)) > Q::int(2));
    counts.elementary_exponential_constant_checks += 2;
    rows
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
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("GradientOrliczObstruction.{t}")).collect();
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
    returned_gradient_family: Vec<FamilyRow>,
    small_interval: SmallInterval,
    large_exponential_arithmetic: Vec<ExponentialRow>,
    counts: Counts,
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
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 5],
    finite_scope: Counts,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (now.as_secs() as i64, now.subsec_micros());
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
    let out = root.join("results/gradient-orlicz-obstruction");
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = Vec::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        authenticated.push((prior.to_string(), hashes.len()));
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-gradient-orlicz-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let family = family_checks(&mut counts);
    println!("Actual returned-gradient family and source transport passed.");
    let small = small_interval_check(&mut counts);
    let exponential = exponential_arithmetic(&mut counts);
    let replay = Replay {
        returned_gradient_family: family,
        small_interval: small,
        large_exponential_arithmetic: exponential,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    for f in [
        "docs/GRADIENT-ORLICZ-OBSTRUCTION.md",
        "docs/RETURN-OCCUPATION-DENSITY.md",
        "docs/REVERSAL-PERSISTENCE.md",
        PRIOR[0],
        PRIOR[1],
        "results/gradient-orlicz-obstruction/replay.json",
    ] {
        files.push(f.to_string());
    }
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(authenticated),
        kernel_scope: [
            "All-parameter membership of the exceptional endpoint in its actual returned progression and interval.",
            "Exact returned scale, retained parent lower bound, and child ceiling.",
            "Cross-multiplied difference and squared-gap bounds and an explicit large integer certificate.",
        ],
        written_scope: [
            "A finite accumulated squared returned gradient is >=25*(6m+2)/4096 at one sampled endpoint.",
            "Every fixed exponential moment exp((G/C)^p), p>1, is unbounded over these actual intervals and progressions.",
            "Corresponding Luxemburg norms have lower growth order m^(1-1/p).",
            "The conjugate of u*log(1+u)^alpha has a lower bound of exponential power 1/alpha.",
            "A uniform complementary norm after summing time contributions cannot pair the current L(log L)^alpha density bounds with these gradients.",
        ],
        finite_scope: counts,
        floating_scope: "None in verification decisions.",
        external_scope: "No new external theorem. Earlier kernel family and return formulas are reused.",
        not_proved: [
            "Unbounded ordinary means of the accumulated gradient or failure of a direct density-gradient pairing.",
            "Failure of every possible use of Orlicz estimates or of an ordinary exponential norm at sufficiently large scale.",
            "A uniform actual weighted-energy bound, escape exclusion, other-cycle exclusion, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: exact gradient obstruction inputs; norm deductions remain written and Collatz unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
