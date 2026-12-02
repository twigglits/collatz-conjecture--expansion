//! Exact replay of shifted envelopes and equal-weight coalescence fibres: complete residue
//! fibres and envelopes through depth 16, large affine lifts, complete target-residue
//! coefficient moments through depth 10, finite evolving fibres in a source window, the
//! complete arrival-label table for starts 1..27, and fresh Lean builds of four sources.
//!
//! No finite plateau is declared permanent. It reproduces the output of the Python script
//! `verify_equal_weight_fibres.py`.

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-equal-weight-fibres.rs";
const LEAN_SOURCES: [&str; 4] = [
    "CollatzPacking.lean",
    "lean/FirstPassagePacking.lean",
    "lean/FinitePathPacking.lean",
    "lean/EqualWeightFibres.lean",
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

/// A big integer written as a JSON number.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::from_str::<serde_json::Number>(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn pow2(e: u64) -> u128 {
    1u128.checked_shl(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

fn pow3(e: u64) -> u128 {
    3u128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

fn step(n: u128) -> u128 {
    if n % 2 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

fn iterate(n: u128, k: u64) -> (u128, u64) {
    let (mut x, mut j) = (n, 0u64);
    for _ in 0..k {
        j += u64::try_from(x % 2).expect("fits in u64");
        x = step(x);
    }
    (x, j)
}

fn envelopes(n: u128, k: u64, y: u128, j: u64) {
    assert!(j <= k);
    assert!(mul(pow3(j), add(n, 1)) <= add(mul(pow2(k), y), pow2(j)));
    assert!(mul(pow2(k), add(y, 1)) <= mul(pow3(j), add(n, pow2(k - j))));
}

#[derive(Serialize)]
struct Maximum {
    odd_count: u64,
    even_count: u64,
    target_residue: u128,
    count: u128,
    smallest_source: u128,
    largest_source: u128,
}

#[derive(Serialize)]
struct Depth {
    depth: u64,
    canonical_residues: u128,
    distinct_weight_target_fibres: usize,
    maxima_by_odd_count: Vec<Maximum>,
}

#[derive(Serialize)]
struct Best {
    moment: u128,
    target_residue: u128,
    target_used: u128,
}

#[derive(Serialize)]
struct MomentDepth {
    depth: u64,
    all_target_residue_classes: u128,
    integer_exponent_maxima: Ordered<Best>,
}

#[derive(Serialize)]
struct Totals {
    residue_envelope_checks: u64,
    large_lift_checks: u64,
    complete_moment_target_classes: u64,
}

/// One complete canonical fibre: (odd count, target) with its size and source range.
struct Fibre {
    j: u64,
    y: u128,
    count: u128,
    lo: u128,
    hi: u128,
}

fn complete_residue_checks() -> (Vec<Depth>, Vec<MomentDepth>, Totals) {
    let (mut records, mut moment_records) = (Vec::new(), Vec::new());
    let (mut residues, mut lifts, mut moment_targets) = (0u64, 0u64, 0u64);
    for k in 0..17u64 {
        let mut index: HashMap<(u64, u128), usize> = HashMap::new();
        let mut fibres: Vec<Fibre> = Vec::new();
        let p3: Vec<u128> = (0..=k).map(pow3).collect();
        for n in 0..pow2(k) {
            let (y, j) = iterate(n, k);
            envelopes(n, k, y, j);
            assert!(y < p3[usize::try_from(j).unwrap()]);
            match index.get(&(j, y)) {
                Some(&i) => {
                    fibres[i].count += 1;
                    fibres[i].hi = n;
                }
                None => {
                    index.insert((j, y), fibres.len());
                    fibres.push(Fibre { j, y, count: 1, lo: n, hi: n });
                }
            }
            residues += 1;
        }
        let mut largest: Vec<Maximum> = Vec::new();
        for f in &fibres {
            let e = k - f.j;
            let pj = p3[usize::try_from(f.j).unwrap()];
            assert!(f.count <= pow2(e));
            assert!(mul(pj, f.hi - f.lo) <= mul(pj - pow2(f.j), pow2(e) - 1));
            if e <= 1 {
                assert!(f.count == 1);
            }
            let row = Maximum {
                odd_count: f.j,
                even_count: e,
                target_residue: f.y,
                count: f.count,
                smallest_source: f.lo,
                largest_source: f.hi,
            };
            match largest.iter_mut().find(|m| m.odd_count == f.j) {
                Some(m) => {
                    if f.count > m.count {
                        *m = row;
                    }
                }
                None => largest.push(row),
            }
        }
        // Replay representatives of every maximal weight group at large lifts.
        for row in &largest {
            let (j, y) = (row.odd_count, row.target_residue);
            for q in [1u128, 7, add(pow2(80), 3)] {
                let mut sources = vec![row.smallest_source, row.largest_source];
                sources.dedup();
                for r in sources {
                    let n = add(mul(pow2(k), q), r);
                    let (yy, jj) = iterate(n, k);
                    assert!((yy, jj) == (add(mul(p3[usize::try_from(j).unwrap()], q), y), j));
                    envelopes(n, k, yy, jj);
                    lifts += 1;
                }
            }
        }
        records.push(Depth {
            depth: k,
            canonical_residues: pow2(k),
            distinct_weight_target_fibres: fibres.len(),
            maxima_by_odd_count: largest,
        });
        if k <= 10 {
            let mut maxima: [Option<Best>; 2] = [None, None];
            // For a given j, every source for target Y lies in one block, so these counts
            // reconstruct the complete fibres. Y >= 3^k makes every source positive.
            for r in 0..p3[usize::try_from(k).unwrap()] {
                let target = add(p3[usize::try_from(k).unwrap()], r);
                let counts: Vec<u128> = (0..=k)
                    .map(|j| {
                        let key = (j, target % p3[usize::try_from(j).unwrap()]);
                        index.get(&key).map_or(0, |&i| fibres[i].count)
                    })
                    .collect();
                for p in [1u64, 2] {
                    let moment = counts.iter().zip(0u64..).fold(0u128, |s, (&c, j)| add(s, mul(c, pow3(p * j))));
                    assert!(mul(pow3(p) - 2, moment) <= pow3(p * (k + 1)) - pow2(k + 1));
                    let slot = &mut maxima[usize::try_from(p).unwrap() - 1];
                    if slot.as_ref().is_none_or(|b| moment > b.moment) {
                        *slot = Some(Best { moment, target_residue: r, target_used: target });
                    }
                }
                moment_targets += 1;
            }
            // The all-odd residue attains the required lower exponential rate.
            assert!(index.get(&(k, p3[usize::try_from(k).unwrap()] - 1)).map(|&i| fibres[i].count) == Some(1));
            let [m1, m2] = maxima;
            moment_records.push(MomentDepth {
                depth: k,
                all_target_residue_classes: p3[usize::try_from(k).unwrap()],
                integer_exponent_maxima: Ordered(vec![
                    ("1".to_string(), m1.unwrap()),
                    ("2".to_string(), m2.unwrap()),
                ]),
            });
        }
        println!("depth {k}: {} residues, {} complete canonical fibres", pow2(k), fibres.len());
    }
    let totals = Totals {
        residue_envelope_checks: residues,
        large_lift_checks: lifts,
        complete_moment_target_classes: moment_targets,
    };
    (records, moment_records, totals)
}

#[derive(Serialize)]
struct Snapshot {
    source: u64,
    time: u64,
    target: u128,
    odd_count: u64,
    all_source_upper_bound: Big,
    searched_source_interval: [u64; 2],
    complete_fibre: bool,
    count_in_search_interval: usize,
    smallest_member: u64,
    largest_member_in_search_interval: u64,
}

#[derive(Serialize)]
struct FirstSmaller {
    time: u64,
    smaller_source: u64,
    complete_fibre_at_this_time: bool,
}

#[derive(Serialize)]
struct Evolution {
    source_limit: u64,
    horizon: u64,
    direct_source_time_checks: u64,
    snapshots: Vec<Snapshot>,
    first_smaller_member_found: Ordered<Option<FirstSmaller>>,
    complete_plateau_through_time: u64,
    first_new_member_time: u64,
    first_new_member: u64,
    witness_first_one_time: u64,
    permanent_stabilization_inferred: bool,
    infinite_fibre_growth_inferred: bool,
}

fn evolving_fibres() -> Evolution {
    let (limit, horizon) = (65536u64, 128u64);
    let starts = [1u64, 27, 159, 6171];
    let at = |n: u64| usize::try_from(n - 1).unwrap();
    let mut values: Vec<u128> = (1..=u128::from(limit)).collect();
    let mut weights = vec![0u64; usize::try_from(limit).unwrap()];
    let mut previous: Vec<BTreeSet<u64>> = vec![BTreeSet::new(); starts.len()];
    let mut snapshots = Vec::new();
    let mut first_smaller: Vec<Option<FirstSmaller>> = starts.iter().map(|_| None).collect();
    let selected_times = [0u64, 1, 8, 16, 34, 35, 36, 64, 76, 77, 96, 128];
    let mut membership_checks = 0u64;
    for k in 0..=horizon {
        let mut targets: Vec<(u128, u64)> = Vec::new();
        for &n in &starts {
            let t = (values[at(n)], weights[at(n)]);
            if !targets.contains(&t) {
                targets.push(t);
            }
        }
        let mut groups: Vec<BTreeSet<u64>> = vec![BTreeSet::new(); targets.len()];
        for (m, (&y, &j)) in (1u64..).zip(values.iter().zip(weights.iter())) {
            if let Some(g) = targets.iter().position(|&t| t == (y, j)) {
                groups[g].insert(m);
            }
            membership_checks += 1;
        }
        let group = |t: (u128, u64)| &groups[targets.iter().position(|&x| x == t).unwrap()];
        for (si, &n) in starts.iter().enumerate() {
            let (y, j) = (values[at(n)], weights[at(n)]);
            let members = group((y, j));
            assert!(previous[si].is_subset(members));
            let pj = BigUint::from(3u8).pow(u32::try_from(j).unwrap());
            let cap = (((BigUint::from(1u8) << k) * y + (BigUint::from(1u8) << j)) / pj) - 1u8;
            let (smallest, largest) = (*members.first().unwrap(), *members.last().unwrap());
            assert!(members.contains(&n) && BigUint::from(largest) <= cap);
            let complete = cap <= BigUint::from(limit);
            if first_smaller[si].is_none() && smallest < n {
                first_smaller[si] = Some(FirstSmaller {
                    time: k,
                    smaller_source: smallest,
                    complete_fibre_at_this_time: complete,
                });
            }
            if n == 1 && k <= 34 {
                assert!(members.len() == 1 && members.contains(&1) && complete);
            }
            if n == 1 && (k == 35 || k == 36) {
                assert!(members.iter().copied().eq([1u64, 159]) && complete);
            }
            if (n == 1 || n == 159) && k >= 35 {
                assert!(group((values[0], weights[0])) == group((values[158], weights[158])));
            }
            if selected_times.contains(&k) {
                snapshots.push(Snapshot {
                    source: n,
                    time: k,
                    target: y,
                    odd_count: j,
                    all_source_upper_bound: Big(cap),
                    searched_source_interval: [1, limit],
                    complete_fibre: complete,
                    count_in_search_interval: members.len(),
                    smallest_member: smallest,
                    largest_member_in_search_interval: largest,
                });
            }
            previous[si] = members.clone();
        }
        if k < horizon {
            for (x, w) in values.iter_mut().zip(weights.iter_mut()) {
                *w += u64::try_from(*x % 2).unwrap();
                *x = step(*x);
            }
        }
    }
    let (mut x, mut first_one) = (159u128, None);
    for k in 0..37u64 {
        if x == 1 && first_one.is_none() {
            first_one = Some(k);
        }
        x = step(x);
    }
    assert!(first_one == Some(36));
    Evolution {
        source_limit: limit,
        horizon,
        direct_source_time_checks: membership_checks,
        snapshots,
        first_smaller_member_found: Ordered(starts.iter().map(|n| n.to_string()).zip(first_smaller).collect()),
        complete_plateau_through_time: 34,
        first_new_member_time: 35,
        first_new_member: 159,
        witness_first_one_time: 36,
        permanent_stabilization_inferred: false,
        infinite_fibre_growth_inferred: false,
    }
}

#[derive(Serialize)]
struct Arrival {
    source: u64,
    first_one_time: i64,
    odd_count_at_first_one: i64,
    arrival_label: i64,
    state_at72: u128,
    odd_count_at72: u64,
}

#[derive(Serialize)]
struct Obstruction {
    complete_sources: Vec<Arrival>,
    witness: u64,
    all_time_conclusion_scope: &'static str,
    universal_smaller_equal_time_equal_weight_mate_claim_refuted: bool,
    broader_coalescence_descent_refuted: bool,
}

fn smaller_mate_obstruction() -> Obstruction {
    let mut rows = Vec::new();
    for n in 1..28u64 {
        let (mut x, mut t, mut j) = (u128::from(n), 0i64, 0i64);
        while x != 1 {
            j += i64::try_from(x % 2).unwrap();
            x = step(x);
            t += 1;
            assert!(t < 1000, "first arrival not established {n}");
        }
        let (y72, w72) = iterate(u128::from(n), 72);
        assert!(y72 == 1 || y72 == 2);
        rows.push(Arrival {
            source: n,
            first_one_time: t,
            odd_count_at_first_one: j,
            arrival_label: t - 2 * j,
            state_at72: y72,
            odd_count_at72: w72,
        });
    }
    let witness = rows.last().unwrap();
    assert!((witness.first_one_time, witness.arrival_label) == (70, -12));
    for row in &rows[..rows.len() - 1] {
        assert!(row.arrival_label != witness.arrival_label);
        assert!((row.state_at72, row.odd_count_at72) != (witness.state_at72, witness.odd_count_at72));
    }
    Obstruction {
        complete_sources: rows,
        witness: 27,
        all_time_conclusion_scope: "The Lean cycle-cancellation theorem extends this complete finite check to all times.",
        universal_smaller_equal_time_equal_weight_mate_claim_refuted: true,
        broader_coalescence_descent_refuted: false,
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
            log: format!("results/equal-weight-fibres/{stem}.log"),
        });
        println!("Lean passed: {source}");
    }
    builds
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    residue_cases: Vec<Depth>,
    coefficient_moment_cases: Vec<MomentDepth>,
    totals: Totals,
    finite_fibre_evolution: Evolution,
    smaller_mate_obstruction: Obstruction,
    new_collatz_counterexample: bool,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 9],
    written_scope: [&'static str; 5],
    python_scope: [&'static str; 6],
    not_proved: [&'static str; 5],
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
    let out = root.join("results/equal-weight-fibres");
    fs::create_dir_all(&out).unwrap();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-equal-weight-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    let (residues, moments, totals) = complete_residue_checks();
    let evolution = evolving_fibres();
    let obstruction = smaller_mate_obstruction();
    let replay = Replay {
        all_checks_passed: true,
        residue_cases: residues,
        coefficient_moment_cases: moments,
        totals,
        finite_fibre_evolution: evolution,
        smaller_mate_obstruction: obstruction,
        new_collatz_counterexample: false,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = [
        "CollatzPacking.lean",
        "lean/FirstPassagePacking.lean",
        "lean/FinitePathPacking.lean",
        "lean/EqualWeightFibres.lean",
        "docs/FINITE-PATH-PACKING.md",
        "docs/EQUAL-WEIGHT-FIBRES.md",
        "results/finite-path-packing/verification.json",
        SELF_PATH,
        "results/equal-weight-fibres/replay.json",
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
            "two all-time finite shifted affine envelopes",
            "fibre span and cardinality at most 2^(even count)",
            "injectivity when there is at most one even step",
            "nesting of equal-time equal-weight coalescence fibres",
            "all-source finite endpoint cap",
            "eventual fibre stabilization conditional on a uniform normalized endpoint bound",
            "complete fibres F34(1)={1} and F35(1)={1,159}",
            "cancellation of later equal-weight merging inside the standard cycle",
            "27 reaches one and has no positive smaller equal-weight mate at any time",
        ],
        written_scope: [
            "sharp uniform exponential growth rate of coefficient moments",
            "reciprocal summability gives the normalized bound for divergent orbits",
            "divergence forces eventual equal-weight fibre stabilization",
            "divergence exists iff an all-prefix coefficient-supercritical start exists",
            "classification of convergent equal-weight coalescence classes by the integer arrival label",
        ],
        python_scope: [
            "complete canonical residue fibres and envelopes through depth16, including zero",
            "large affine lifts of representatives from every maximum-weight group",
            "complete target-residue coefficient moments through depth10 at integer exponents1,2",
            "finite evolving fibres in an explicit source window, with completeness flags",
            "independent replay of the complete plateau and its convergent new member",
            "complete convergence and arrival-label table for starts1..27",
        ],
        not_proved: [
            "unbounded fibre growth for every start",
            "universal coefficient stopping",
            "exclusion of nontrivial positive cycles",
            "vanishing fixed-floor survivor mass",
            "the full Collatz conjecture",
        ],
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
    println!("All finite fibre checks passed. The universal growth premise and Collatz remain unresolved.");
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
