//! Exact replay of finite-path packing and first-entry transport: first entries of complete
//! source shells above power-of-two floors with exact rational reverse products and correction
//! sums, fixed-time fibre bounds, selected finite and truncated-prefix image transfers, one long
//! first passage above the explicit large-floor threshold, and fresh Lean builds of four sources.
//!
//! The all-length entropy induction and the infinite shell summation stay written arguments. It
//! reproduces the output of the Python script `verify_finite_path_packing.py`.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-finite-path-packing.rs";
const LEAN_SOURCES: [&str; 4] = [
    "CollatzPacking.lean",
    "lean/FirstPassagePacking.lean",
    "lean/PackingExponent.lean",
    "lean/FinitePathPacking.lean",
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

/// An exact reduced fraction with positive denominator, like Python's `Fraction`.
#[derive(Clone)]
struct Frac {
    n: BigInt,
    d: BigInt,
}

fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    if a < BigInt::zero() { -a } else { a }
}

impl Frac {
    fn new(n: BigInt, d: BigInt) -> Frac {
        assert!(!d.is_zero());
        let g = gcd(n.clone(), d.clone());
        let (mut n, mut d) = (n / &g, d / &g);
        if d < BigInt::zero() {
            n = -n;
            d = -d;
        }
        Frac { n, d }
    }
    fn int(n: impl Into<BigInt>) -> Frac {
        Frac { n: n.into(), d: BigInt::one() }
    }
    fn mul(&self, o: &Frac) -> Frac {
        Frac::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn add(&self, o: &Frac) -> Frac {
        Frac::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Frac) -> Frac {
        Frac::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn cmp(&self, o: &Frac) -> Ordering {
        (&self.n * &o.d).cmp(&(&o.n * &self.d))
    }
    fn le(&self, o: &Frac) -> bool {
        self.cmp(o) != Ordering::Greater
    }
    fn lt(&self, o: &Frac) -> bool {
        self.cmp(o) == Ordering::Less
    }
    fn eq(&self, o: &Frac) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn bigint(n: &BigUint) -> BigInt {
    BigInt::from(n.clone())
}

fn pow3(e: usize) -> BigUint {
    BigUint::from(3u32).pow(u32::try_from(e).expect("fits in u32"))
}

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1u32 } else { n >> 1u32 }
}

fn first_entry(n: &BigUint, floor: &BigUint) -> Vec<BigUint> {
    assert!(n > floor && *floor >= big(1));
    let mut path = vec![n.clone()];
    let mut seen: HashSet<BigUint> = HashSet::new();
    seen.insert(n.clone());
    while path[path.len() - 1] > *floor {
        let x = step(&path[path.len() - 1]);
        assert!(!seen.contains(&x), "repetition before entry");
        path.push(x.clone());
        seen.insert(x);
        assert!(path.len() < 20000, "fuel exhausted; entry not proved");
    }
    assert!(path.len() == seen.len());
    let (last, before) = (&path[path.len() - 1], &path[path.len() - 2]);
    assert!(!before.bit(0) && *before == last * 2u32);
    assert!(*floor < last * 2u32 && last * 2u32 <= floor * 2u32);
    path
}

/// The product computed directly and compared with endpoint arithmetic.
fn correction(path: &[BigUint], floor: &BigUint) -> (usize, usize, BigUint, Frac, Frac) {
    assert!(!floor.is_zero() && (floor & (floor - 1u32)).is_zero());
    let odd_successors: Vec<&BigUint> = path.windows(2).filter(|w| w[0].bit(0)).map(|w| &w[1]).collect();
    assert!(odd_successors.len() == odd_successors.iter().collect::<HashSet<_>>().len());
    assert!(odd_successors.iter().all(|y| **y > *floor));
    let (mut product, mut loss) = (Frac::int(1), Frac::int(0));
    let mut shells: BTreeMap<u64, u64> = BTreeMap::new();
    for y in &odd_successors {
        let y2: BigInt = bigint(y) * 2;
        product = product.mul(&Frac::new(&y2 - 1, y2.clone()));
        loss = loss.add(&Frac::new(BigInt::one(), y2));
        let r = y.bits() - floor.bits();
        assert!((floor << r) <= **y && **y < (floor << (r + 1)));
        *shells.entry(r).or_insert(0) += 1;
    }
    let (h, j) = (path.len() - 1, odd_successors.len());
    let y = path[path.len() - 1].clone();
    let endpoint_product = Frac::new(bigint(&path[0]) * bigint(&pow3(j)), bigint(&(BigUint::one() << h)) * bigint(&y));
    assert!(product.eq(&endpoint_product));
    assert!(Frac::int(1).sub(&loss).le(&product) && product.le(&Frac::int(1)));
    assert!(loss.le(&Frac::new(BigInt::from(j), bigint(&((floor + 1u32) * 2u32)))));
    let mut shell_bound = Frac::int(0);
    for (r, c) in &shells {
        shell_bound = shell_bound.add(&Frac::new(BigInt::from(*c), bigint(&((floor << *r) * 2u32))));
    }
    assert!(loss.le(&shell_bound));
    // A finite-instance check of the explicit written estimate, with integer powers only.
    assert!(shell_bound.n.pow(20) * bigint(floor) < BigInt::from(4096u32).pow(20) * shell_bound.d.pow(20));
    for (r, c) in &shells {
        assert!(BigUint::from(*c).pow(20) <= BigUint::from(256u32).pow(20) * (floor << *r).pow(19));
    }
    (h, j, y, loss, product)
}

#[derive(Default)]
struct Totals {
    first_entry_paths: u64,
    shortcut_steps: u64,
    image_checks: u64,
    fixed_weight_groups: u64,
    boundary_checks: u64,
    interval_checks: u64,
    selected_paths_for_transfer: u64,
    fixed_time_fibres: u64,
}

impl Serialize for Totals {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut m = serializer.serialize_map(Some(8))?;
        m.serialize_entry("first_entry_paths", &self.first_entry_paths)?;
        m.serialize_entry("shortcut_steps", &self.shortcut_steps)?;
        m.serialize_entry("image_checks", &self.image_checks)?;
        m.serialize_entry("fixed_weight_groups", &self.fixed_weight_groups)?;
        m.serialize_entry("boundary_checks", &self.boundary_checks)?;
        m.serialize_entry("interval_checks", &self.interval_checks)?;
        m.serialize_entry("selected_paths_for_transfer", &self.selected_paths_for_transfer)?;
        m.serialize_entry("fixed_time_fibres", &self.fixed_time_fibres)?;
        m.end()
    }
}

fn comb(k: u64, j: u64) -> BigUint {
    let mut c = BigUint::one();
    for i in 0..j {
        c = c * (k - i) / (i + 1);
    }
    c
}

/// Checks shortened prefixes too, so the endpoint need not be an entry.
/// Returns (image_checks, groups_checked, boundary_checks, interval_checks).
fn check_transfers(path: &[BigUint]) -> (u64, u64, u64, u64) {
    let (mut image_checks, mut groups_checked, mut boundary_checks, mut interval_checks) = (0u64, 0u64, 0u64, 0u64);
    let full = path.len() - 1;
    let lengths: BTreeSet<usize> = [full, full / 2].into_iter().collect();
    for n_len in lengths {
        let prefix = &path[..n_len + 1];
        let values: HashSet<&BigUint> = prefix.iter().collect();
        assert!(values.len() == n_len + 1);
        let mut odd_prefix = vec![0usize];
        for x in prefix {
            odd_prefix.push(odd_prefix[odd_prefix.len() - 1] + usize::from(x.bit(0)));
        }
        let mut ks: BTreeSet<usize> = (1..=(n_len + 1).min(12)).collect();
        ks.insert(n_len + 2);
        for k in ks {
            let terminal: Vec<usize> = (0..=n_len).filter(|t| t + k > n_len).collect();
            assert!(terminal.len() == k.min(n_len + 1));
            assert!(terminal.iter().map(|t| n_len - t).collect::<BTreeSet<_>>().len() == terminal.len());
            assert!(terminal.iter().all(|t| n_len - t < k));
            boundary_checks += 1;
            let mut index: HashMap<(BigUint, usize), usize> = HashMap::new();
            let mut groups: Vec<((BigUint, usize), usize)> = Vec::new();
            let mut images: Vec<&BigUint> = Vec::new();
            for t in 0..(n_len + 1).saturating_sub(k) {
                let n = &prefix[t];
                let k32 = u32::try_from(k).expect("fits in u32");
                let q = n >> k32;
                let residue = n & ((BigUint::one() << k32) - 1u32);
                let j = odd_prefix[t + k] - odd_prefix[t];
                let (mut r, mut residue_weight) = (residue, 0usize);
                for _ in 0..k {
                    residue_weight += usize::from(r.bit(0));
                    r = step(&r);
                }
                assert!(residue_weight == j);
                let image = &prefix[t + k];
                let a = &q * pow3(j);
                assert!(*image == &a + &r);
                assert!(a <= *image && *image < (&q + 1u32) * pow3(j));
                let slot = *index.entry((q.clone(), j)).or_insert_with(|| {
                    groups.push(((q, j), 0));
                    groups.len() - 1
                });
                groups[slot].1 += 1;
                images.push(image);
                image_checks += 1;
            }
            assert!(images.len() == images.iter().collect::<HashSet<_>>().len());
            for ((q, j), size) in &groups {
                let a = q * pow3(*j);
                let ambient = values.iter().filter(|v| ***v >= a && ***v < &a + pow3(*j)).count();
                assert!(*size <= ambient);
                assert!(BigUint::from(*size) <= comb(u64::try_from(k).unwrap(), u64::try_from(*j).unwrap()));
                groups_checked += 1;
            }
        }
        // Aligned and half-shifted intervals at all dyadic widths up to the peak.
        // These are samples of (1), not a proof for every interval and prefix.
        let peak_bits = prefix.iter().max().unwrap().bits();
        for ell in 0..=peak_bits {
            let width = BigUint::one() << ell;
            let shifts: BTreeSet<BigUint> = [BigUint::zero(), &width >> 1u32].into_iter().collect();
            for shift in shifts {
                // Values below the shift fall in buckets with q * width + shift < 0, which are skipped.
                let mut buckets: HashMap<BigUint, usize> = HashMap::new();
                for v in &values {
                    if **v >= shift {
                        *buckets.entry((*v - &shift) / &width).or_insert(0) += 1;
                    }
                }
                for count in buckets.values() {
                    assert!(BigUint::from(*count).pow(20) <= BigUint::from(256u32).pow(20) * width.pow(19));
                    interval_checks += 1;
                }
            }
        }
    }
    (image_checks, groups_checked, boundary_checks, interval_checks)
}

#[derive(Serialize)]
struct Largest {
    size: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    time: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    landing: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    odd_count: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sources: Option<Vec<u64>>,
}

#[derive(Serialize)]
struct Case {
    floor: u64,
    source_interval: [u64; 2],
    source_count: u64,
    longest_first_entry_time: usize,
    first_longest_source: u64,
    sources_with_correction_sum_at_most_one_third: u64,
    excluded_sources_from_fibre_margin: u64,
    max_correction_sum_numerator: String,
    max_correction_sum_denominator: String,
    qualified_fibre_count: usize,
    qualified_fibres_with_collisions: u64,
    largest_qualified_fibre: Largest,
}

fn finite_shells() -> (Vec<Case>, Totals) {
    let mut cases = Vec::new();
    let mut totals = Totals::default();
    let one_third = Frac::new(BigInt::one(), BigInt::from(3));
    let two_thirds = Frac::new(BigInt::from(2), BigInt::from(3));
    for floor in [1u64, 2, 16, 64, 256, 1024] {
        for x in [2 * floor, 4 * floor, 8 * floor] {
            let mut index: HashMap<(usize, BigUint), usize> = HashMap::new();
            let mut fibres: Vec<((usize, BigUint), Vec<(u64, usize, Frac)>)> = Vec::new();
            let (mut max_h, mut max_h_start): (Option<usize>, u64) = (None, 0);
            let mut max_loss = Frac::int(0);
            let mut qualified = 0u64;
            for n in x..2 * x {
                let path = first_entry(&big(n), &big(floor));
                let (h, j, y, loss, product) = correction(&path, &big(floor));
                totals.first_entry_paths += 1;
                totals.shortcut_steps += u64::try_from(h).unwrap();
                if max_h.is_none_or(|m| h > m) {
                    max_h = Some(h);
                    max_h_start = n;
                }
                if max_loss.lt(&loss) {
                    max_loss = loss.clone();
                }
                if loss.le(&one_third) {
                    assert!(two_thirds.le(&product));
                    let slot = *index.entry((h, y.clone())).or_insert_with(|| {
                        fibres.push(((h, y), Vec::new()));
                        fibres.len() - 1
                    });
                    fibres[slot].1.push((n, j, loss));
                    qualified += 1;
                }
                if n - x < 8 || n % 257 == 0 {
                    let (a, b, c, d) = check_transfers(&path);
                    totals.image_checks += a;
                    totals.fixed_weight_groups += b;
                    totals.boundary_checks += c;
                    totals.interval_checks += d;
                    totals.selected_paths_for_transfer += 1;
                }
            }
            let mut collisions = 0u64;
            let mut largest = Largest { size: 0, time: None, landing: None, odd_count: None, sources: None };
            for ((h, y), members) in &fibres {
                let j = members[0].1;
                assert!(members.iter().all(|m| m.1 == j));
                let mut delta = members[0].2.clone();
                for m in members {
                    if delta.lt(&m.2) {
                        delta = m.2.clone();
                    }
                }
                let b = Frac::new(bigint(&(BigUint::one() << *h)) * bigint(y), bigint(&pow3(j)));
                assert!(b.lt(&Frac::int(3 * x)));
                let lower = Frac::int(1).sub(&delta).mul(&b);
                assert!(members.iter().all(|m| lower.le(&Frac::int(m.0)) && Frac::int(m.0).le(&b)));
                let size = Frac::int(members.len() as u64);
                let first = Frac::int(1).add(&delta.mul(&b));
                assert!(size.le(&first) && first.le(&Frac::int(1).add(&Frac::int(3).mul(&delta).mul(&Frac::int(x)))));
                totals.fixed_time_fibres += 1;
                collisions += u64::from(members.len() > 1);
                if members.len() > largest.size {
                    largest = Largest {
                        size: members.len(),
                        time: Some(*h),
                        landing: Some(u64::try_from(y).expect("fits in u64")),
                        odd_count: Some(j),
                        sources: Some(members.iter().map(|m| m.0).collect()),
                    };
                }
            }
            println!(
                "Y={floor} shell=[{x},{}): {x} first entries, largest qualified fibre={}",
                2 * x,
                largest.size
            );
            cases.push(Case {
                floor,
                source_interval: [x, 2 * x],
                source_count: x,
                longest_first_entry_time: max_h.unwrap(),
                first_longest_source: max_h_start,
                sources_with_correction_sum_at_most_one_third: qualified,
                excluded_sources_from_fibre_margin: x - qualified,
                max_correction_sum_numerator: max_loss.n.to_string(),
                max_correction_sum_denominator: max_loss.d.to_string(),
                qualified_fibre_count: fibres.len(),
                qualified_fibres_with_collisions: collisions,
                largest_qualified_fibre: largest,
            });
        }
    }
    (cases, totals)
}

/// The long first-passage witness; every number in it fits in u64.
#[derive(Serialize)]
struct Witness {
    #[serde(rename = "family_K")]
    family_k: u64,
    power_target_exponent: u64,
    floor_power_of_two: u64,
    source_bits: u64,
    source_sha256_hexadecimal: String,
    first_entry_time: usize,
    odd_count: usize,
    entry_is_exactly_the_floor: bool,
    explicit_uniform_margin_applies: bool,
    distinct_states: usize,
    exact_product_and_sum_checked: bool,
}

fn large_floor_witness() -> Witness {
    let (k, exponent) = (9u64, 3u64.pow(8));
    let target = BigUint::one() << exponent;
    let m = pow3(usize::try_from(k).unwrap());
    let numerator = target + 1u32;
    assert!((&numerator % &m).is_zero());
    let q = &numerator / &m;
    let n = (BigUint::one() << k) * q - 1u32;
    let floor = BigUint::one() << 300u32;
    assert!(floor >= BigUint::from(12288u32).pow(20));
    let path = first_entry(&n, &floor);
    let (h, j, y, loss, product) = correction(&path, &floor);
    assert!(h == usize::try_from(k + exponent - 300).unwrap() && j == usize::try_from(k).unwrap() && y == floor);
    assert!(loss.lt(&Frac::new(BigInt::one(), BigInt::from(3))) && Frac::new(BigInt::from(2), BigInt::from(3)).lt(&product));
    Witness {
        family_k: k,
        power_target_exponent: exponent,
        floor_power_of_two: 300,
        source_bits: n.bits(),
        source_sha256_hexadecimal: hex(&Sha256::digest(format!("0x{n:x}").as_bytes())),
        first_entry_time: h,
        odd_count: j,
        entry_is_exactly_the_floor: true,
        explicit_uniform_margin_applies: true,
        distinct_states: path.len(),
        exact_product_and_sum_checked: true,
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    command: Vec<String>,
    returncode: i32,
    log: String,
}

fn build_lean(root: &Path, out: &Path, directory: &Path) -> Vec<Build> {
    let mut builds = Vec::new();
    for source in LEAN_SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["sorryAx", "ofReduceBool", "warning:"].iter().any(|s| text.contains(s)));
        builds.push(Build {
            source: source.to_string(),
            command,
            returncode,
            log: format!("results/finite-path-packing/{stem}.log"),
        });
        println!("Lean passed: {source}");
    }
    builds
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    complete_source_shells: Vec<Case>,
    totals: Totals,
    large_floor_witness: Witness,
    new_collatz_counterexample: bool,
    universal_first_entry_proved: bool,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 6],
    written_scope: [&'static str; 5],
    python_scope: [&'static str; 5],
    not_proved: [&'static str; 4],
    external_source_scope: &'static str,
    lean_version: String,
    builds: Vec<Build>,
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

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/finite-path-packing");
    fs::create_dir_all(&out).unwrap();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-finite-path-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    let (cases, totals) = finite_shells();
    let large = large_floor_witness();
    let verified = totals.first_entry_paths;
    let replay = Replay {
        all_checks_passed: true,
        complete_source_shells: cases,
        totals,
        large_floor_witness: large,
        new_collatz_counterexample: false,
        universal_first_entry_proved: false,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = [
        "CollatzPacking.lean",
        "lean/FirstPassagePacking.lean",
        "lean/PackingExponent.lean",
        "lean/FinitePathPacking.lean",
        "docs/ORBIT-PACKING-BOOTSTRAP.md",
        "docs/FINITE-PATH-PACKING.md",
        SELF_PATH,
        "results/finite-path-packing/replay.json",
    ]
    .map(String::from)
    .to_vec();
    files.extend(builds.iter().map(|b| b.log.clone()));
    let lean_version = Command::new("lean").arg("--version").output().expect("could not start lean");
    assert!(lean_version.status.success());
    let record = Record {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel_scope: [
            "first entry implies a simple finite prefix",
            "at most k terminal positions lack a k-step image inside the prefix",
            "fixed-time injectivity and local image packing on the remaining positions",
            "even final entry and landing in (H/2,H]",
            "unique odd count in a dyadic source shell under a 2/3 reverse-product margin",
            "exact integer constants supporting the entropy and reciprocal estimates",
        ],
        written_scope: [
            "uniform 256 L^sigma packing for finite simple trajectories",
            "extension to the distinct value set of every individual orbit",
            "uniform reciprocal bound 8192 Y^(-1/20) on distinct values above Y",
            "time-independent first-entry correction and reverse product",
            "fixed-time first-entry fibre bound and its restriction on summing over time",
        ],
        python_scope: [
            "complete finite source shells and direct first-entry replay",
            "exact rational reverse products, correction sums, and finite shell estimates",
            "fixed-time fibre odd-count uniqueness and interval width",
            "selected finite and truncated-prefix image transfers and boundary counts",
            "one long exact first passage above the explicit large-floor threshold",
        ],
        not_proved: [
            "an all-time union bound over possible entry times",
            "universal finite entry",
            "vanishing weighted survivor mass",
            "exclusion of all nontrivial cycles or divergent orbits",
        ],
        external_source_scope: "The elementary fibre argument was motivated by Shaik draft Section 4; no global theorem or foreign code from that source is assumed.",
        lean_version: String::from_utf8(lean_version.stdout).unwrap().trim().to_string(),
        builds,
        sha256: Ordered(
            files
                .iter()
                .map(|f| (f.clone(), hex(&Sha256::digest(fs::read(root.join(f)).unwrap()))))
                .collect(),
        ),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!(
        "Verified {verified} finite first entries plus the large-floor witness. Universal entry and Collatz remain unresolved."
    );
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
