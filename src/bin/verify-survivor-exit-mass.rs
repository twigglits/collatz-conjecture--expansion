//! Exact finite certificates for the full weighted survivor mass: the first floor-entry time of
//! every start up to 2,000,000 (floor 64), a direct replay and a first-return certificate for it,
//! and exact integer enclosures of the weighted survivor mass and the relative loss at each
//! horizon, compared with the older weighted-survivors intervals. It first re-hashes the files
//! named by two prior records, then writes results/survivor-exit-mass/{replay,verification}.json.
//!
//! It reproduces the output of the Python script `verify_survivor_exit_mass.py`. Values above
//! 64 bits (weights, masses, tails) are `u128` or `BigUint`/`BigInt`; none can wrap.
//! No Collatz proof: a failed sufficient test is not a refutation of contraction.

use num_bigint::{BigInt, BigUint};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_SOURCE: &str = "src/bin/verify-survivor-exit-mass.rs";
const FLOOR: u64 = 64;
const LIMIT: u64 = 2_000_000;
const SCALE: u128 = 1 << 96;

/// A JSON value that keeps insertion order and prints like `json.dumps(obj, indent=2)`.
enum J {
    Int(u128),
    Bool(bool),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

fn s(text: &str) -> J {
    J::Str(text.to_owned())
}

fn obj(items: Vec<(&str, J)>) -> J {
    J::Obj(items.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
}

fn pair(a: u128, b: u128) -> J {
    J::Arr(vec![J::Int(a), J::Int(b)])
}

fn strs(items: &[&str]) -> J {
    J::Arr(items.iter().map(|t| s(t)).collect())
}

fn dump(value: &J, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth + 1);
    let close = "  ".repeat(depth);
    match value {
        J::Int(n) => out.push_str(&n.to_string()),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Str(t) => out.push_str(&format!("{t:?}")), // ASCII text without escapes beyond quotes
        J::Arr(items) if items.is_empty() => out.push_str("[]"),
        J::Obj(items) if items.is_empty() => out.push_str("{}"),
        J::Arr(items) => {
            out.push_str("[\n");
            for (i, item) in items.iter().enumerate() {
                out.push_str(&pad);
                dump(item, depth + 1, out);
                out.push_str(if i + 1 < items.len() { ",\n" } else { "\n" });
            }
            out.push_str(&close);
            out.push(']');
        }
        J::Obj(items) => {
            out.push_str("{\n");
            for (i, (k, v)) in items.iter().enumerate() {
                out.push_str(&format!("{pad}{k:?}: "));
                dump(v, depth + 1, out);
                out.push_str(if i + 1 < items.len() { ",\n" } else { "\n" });
            }
            out.push_str(&close);
            out.push('}');
        }
    }
}

fn json_text(value: &J) -> String {
    let mut out = String::new();
    dump(value, 0, &mut out);
    out
}

fn step(n: u128) -> u128 {
    if n % 2 == 1 { (3 * n + 1) / 2 } else { n / 2 }
}

fn big(n: u128) -> BigUint {
    BigUint::from(n)
}

fn scale_squared() -> BigUint {
    BigUint::from(1u8) << 192
}

fn floor_weight(n: u64) -> u128 {
    let n3 = big(n as u128).pow(3);
    let a = (scale_squared() / &n3).sqrt();
    let next = &a + 1u8;
    assert!(&a * &a * &n3 <= scale_squared() && scale_squared() < &next * &next * &n3);
    u128::try_from(a).unwrap()
}

fn floor_reciprocal_root(n: &BigUint) -> u128 {
    let a = (scale_squared() / n).sqrt();
    let next = &a + 1u8;
    assert!(&a * &a * n <= scale_squared() && scale_squared() < &next * &next * n);
    u128::try_from(a).unwrap()
}

fn sha_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    sha_hex(&fs::read(path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display())))
}

fn validate_previous(root: &Path) -> Vec<J> {
    let mut rows = Vec::new();
    for name in ["weighted-survivors", "fibre-prefix-bound"] {
        let relative = format!("results/{name}/verification.json");
        let record: serde_json::Value = serde_json::from_str(&fs::read_to_string(root.join(&relative)).unwrap()).unwrap();
        let hashes = record["sha256"].as_object().expect("sha256 map");
        for (file, expected) in hashes {
            assert_eq!(digest(&root.join(file)), expected.as_str().unwrap(), "previous verification is stale {file}");
        }
        rows.push(obj(vec![
            ("manifest", J::Str(relative)),
            ("matched_hashes", J::Int(hashes.len() as u128)),
            ("scope", s("reused verification; no new Lean build claimed")),
        ]));
    }
    rows
}

fn hitting_table() -> (Vec<i32>, J) {
    let mut times = vec![-1i32; LIMIT as usize + 1];
    for n in 1..=FLOOR as usize {
        times[n] = 0;
    }
    let (mut records, mut high) = (Vec::new(), 0i32);
    let mut path: Vec<u128> = Vec::new();
    for n in FLOOR + 1..=LIMIT {
        let mut x = n as u128;
        path.clear();
        while x > LIMIT as u128 || times[x as usize] < 0 {
            path.push(x);
            assert!(path.len() <= 10000, "finite replay guard exceeded {n}");
            x = step(x);
        }
        let mut t = times[x as usize];
        for &y in path.iter().rev() {
            t += 1;
            if y <= LIMIT as u128 {
                times[y as usize] = t;
            }
        }
        if times[n as usize] > high {
            high = times[n as usize];
            records.push(obj(vec![("source", J::Int(n as u128)), ("first_floor_entry", J::Int(high as u128))]));
        }
        if n % 500000 == 0 {
            println!("first-entry table: all starts through {n}");
        }
    }
    assert_eq!(high, 335);
    assert!(times[1..].iter().all(|&t| t >= 0));
    let mut hasher = Sha256::new();
    let mut chunk = String::new();
    for n in 1..=LIMIT as usize {
        chunk.push_str(&format!("{n},{}\n", times[n]));
        if chunk.len() > 1 << 16 {
            hasher.update(chunk.as_bytes());
            chunk.clear();
        }
    }
    hasher.update(chunk.as_bytes());
    let table_sha: String = hasher.finalize().iter().map(|b| format!("{b:02x}")).collect();
    let table = obj(vec![
        ("source_interval", pair(1, LIMIT as u128)),
        ("floor", J::Int(FLOOR as u128)),
        ("all_sources_reach_floor_in_python", J::Bool(true)),
        ("maximum_first_entry_time", J::Int(high as u128)),
        ("record_first_entry_times", J::Arr(records)),
        ("table_row_format", s("source,first_floor_entry\n")),
        ("table_sha256", J::Str(table_sha)),
        ("kernel_verification_of_this_table_claimed", J::Bool(false)),
    ]);
    (times, table)
}

fn direct_replay(times: &[i32]) -> J {
    let mut by_time: Vec<Option<(u64, u64)>> = Vec::new();
    for n in 1..=LIMIT {
        let t = times[n as usize] as usize;
        if by_time.len() <= t {
            by_time.resize(t + 1, None);
        }
        by_time[t] = Some(match by_time[t] {
            None => (n, n),
            Some((first, _)) => (first, n),
        });
    }
    let mut extra: BTreeSet<u64> = (65537..=LIMIT).step_by(997).collect();
    extra.insert(LIMIT);
    for &(first, last) in by_time.iter().flatten() {
        extra.insert(first);
        extra.insert(last);
    }
    for n in 1..=65536 {
        extra.remove(&n);
    }
    let mut steps = 0u64;
    for n in (1..=65536u64).chain(extra.iter().copied()) {
        let (mut x, mut t) = (n as u128, 0i32);
        while x > FLOOR as u128 {
            x = step(x);
            t += 1;
            assert!(t <= 10000, "independent replay guard exceeded {n}");
        }
        assert_eq!(t, times[n as usize], "{n}");
        steps += t as u64;
    }
    // A physical first-return edge for every table row.
    let (mut inside, mut outside, mut return_steps) = (0u64, 0u64, 0u64);
    assert!((1..=FLOOR as usize).all(|n| times[n] == 0));
    for n in FLOOR + 1..=LIMIT {
        let (mut y, mut length) = (step(n as u128), 1i32);
        if y <= LIMIT as u128 {
            inside += 1;
        } else {
            outside += 1;
        }
        while y > LIMIT as u128 {
            y = step(y);
            length += 1;
            assert!(length <= 10000, "first-return certificate guard exceeded {n}");
        }
        assert_eq!(times[n as usize], times[y as usize] + length);
        assert!(times[y as usize] < times[n as usize]);
        return_steps += length as u64;
    }
    assert_eq!(inside + outside, LIMIT - FLOOR);
    obj(vec![
        ("complete_direct_interval", pair(1, 65536)),
        ("additional_sources", J::Int(extra.len() as u128)),
        ("direct_step_count", J::Int(steps as u128)),
        ("attained_time_layers", J::Int(by_time.iter().flatten().count() as u128)),
        ("in_table_step_recurrences", J::Int(inside as u128)),
        ("outside_excursion_recurrences", J::Int(outside as u128)),
        ("first_return_certificate_step_count", J::Int(return_steps as u128)),
        ("all_nonbase_table_rows_independently_certified", J::Int((inside + outside) as u128)),
    ])
}

fn interval(value: &serde_json::Value) -> (BigInt, BigInt) {
    let a = value.as_array().expect("interval");
    (a[0].to_string().parse().unwrap(), a[1].to_string().parse().unwrap())
}

fn exact_mass_certificates(root: &Path, times: &[i32]) -> J {
    let horizon = *times.iter().max().unwrap() as usize;
    let (mut weights, mut counts) = (vec![0u128; horizon + 1], vec![0u128; horizon + 1]);
    for n in FLOOR + 1..=LIMIT {
        let t = times[n as usize] as usize;
        weights[t] += floor_weight(n);
        counts[t] += 1;
    }
    assert_eq!(counts.iter().sum::<u128>(), (LIMIT - FLOOR) as u128);
    let (mut mass, mut count) = (weights.iter().sum::<u128>(), counts.iter().sum::<u128>());
    let tail_hi = 2 * (floor_reciprocal_root(&big(LIMIT as u128)) + 1);
    let (mut rows, mut good): (Vec<J>, Vec<usize>) = (Vec::new(), Vec::new());
    // (mass_lo, mass_hi, loss_lo, loss_hi) per horizon, for the comparisons with the older record.
    let mut kept: Vec<[u128; 4]> = Vec::new();
    for k in 0..=horizon {
        mass -= weights[k];
        count -= counts[k];
        let start = (BigUint::from(FLOOR) << k).max(big(LIMIT as u128));
        let mass_lo = mass + 2 * floor_reciprocal_root(&(start + 1u8));
        let mass_hi = mass + count + tail_hi;
        assert!(mass_lo <= mass_hi && mass_hi > 0);
        let loss_lo = if k < horizon { weights[k + 1] } else { 0 };
        let known_exit_count = if k < horizon { counts[k + 1] } else { 0 };
        let complete_exit = (BigUint::from(FLOOR) << (k + 1)) <= big(LIMIT as u128);
        let loss_hi = loss_lo + known_exit_count + if complete_exit { 0 } else { tail_hi };
        let passed = big(1000 * loss_lo) >= big(7 * mass_hi);
        if passed {
            good.push(k);
        }
        kept.push([mass_lo, mass_hi, loss_lo, loss_hi]);
        rows.push(obj(vec![
            ("k", J::Int(k as u128)),
            ("mass_scaled_interval", pair(mass_lo, mass_hi)),
            ("known_survivor_count", J::Int(count)),
            ("known_survivor_mass_lower_numerator", J::Int(mass)),
            ("known_exit_count", J::Int(known_exit_count)),
            ("exit_mass_scaled_interval", pair(loss_lo, loss_hi)),
            ("complete_exit_layer_in_source_window", J::Bool(complete_exit)),
            ("relative_loss_lower_fraction", pair(loss_lo, mass_hi)),
            ("mass_ratio_upper_fraction", pair(mass_hi - loss_lo, mass_hi)),
            ("certifies_ratio_at_most_993_over_1000", J::Bool(passed)),
            ("failed_test_is_not_a_refutation_of_contraction", J::Bool(!passed)),
        ]));
    }
    let expected: Vec<usize> = (0..127).chain([128]).collect();
    assert_eq!(good, expected);
    // The decimal sentence in the note is itself certified by integer comparison.
    let [_, hi128, lo128, _] = [kept[128][0], kept[128][1], kept[128][2], kept[128][3]];
    assert!(big(100_000_000) * big(lo128) > big(711966) * big(hi128));
    let text = fs::read_to_string(root.join("results/weighted-survivors/replay.json")).unwrap();
    let old: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(old["scale"].as_str().unwrap().parse::<BigInt>().unwrap(), BigInt::from(SCALE));
    let old_rows = old["rows"].as_array().unwrap();
    let row_k = |row: &serde_json::Value| row["k"].as_u64().unwrap() as usize;
    for row in old_rows {
        let (lo, hi) = interval(&row["mass_scaled_interval"]);
        let [new_lo, new_hi, _, _] = kept[row_k(row)];
        assert!(lo.clone().max(new_lo.into()) <= hi.min(new_hi.into()));
    }
    for w in old_rows.windows(2) {
        let (lo, hi) = interval(&w[0]["mass_scaled_interval"]);
        let (nlo, nhi) = interval(&w[1]["mass_scaled_interval"]);
        let [_, _, dl, dh] = kept[row_k(&w[0])];
        assert!((lo - nhi).max(dl.into()) <= (hi - nlo).min(dh.into()));
    }
    let (n_old, n_exit) = (old_rows.len() as u128, old_rows.len() as u128 - 1);
    println!("Certified {} actual mass contractions: k=0..126 and k=128.", good.len());
    obj(vec![
        ("scale", J::Int(SCALE)),
        ("source_cutoff", J::Int(LIMIT as u128)),
        ("whole_tail_upper_numerator", J::Int(tail_hi)),
        ("rows", J::Arr(rows)),
        ("certified_horizons", J::Arr(good.iter().map(|&k| J::Int(k as u128)).collect())),
        ("first_failed_sufficient_test", J::Int(127)),
        ("older_mass_interval_comparisons", J::Int(n_old)),
        ("older_exit_interval_comparisons", J::Int(n_exit)),
        ("all_time_contraction_claimed", J::Bool(false)),
        ("infinitely_many_contractions_claimed", J::Bool(false)),
    ])
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = i64::try_from(t.as_secs()).unwrap();
    let rem = secs % 86_400;
    let z = secs / 86_400 + 719_468;
    let era = z / 146_097;
    let doe = z % 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let micros = t.subsec_micros();
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

fn main() {
    let root = PathBuf::from(ROOT);
    let out_dir = root.join("results/survivor-exit-mass");
    fs::create_dir_all(&out_dir).unwrap();
    let dependencies = validate_previous(&root);
    let (times, table) = hitting_table();
    let direct = direct_replay(&times);
    let masses = exact_mass_certificates(&root, &times);
    let report = obj(vec![
        ("all_checks_passed", J::Bool(true)),
        ("floor", J::Int(FLOOR as u128)),
        ("exponent", s("3/2")),
        ("first_entry_table", table),
        ("independent_direct_replay", direct),
        ("mass_certificates", masses),
        ("collatz_status", s("unresolved")),
    ]);
    fs::write(out_dir.join("replay.json"), json_text(&report) + "\n").unwrap();
    let files = [
        SELF_SOURCE, "docs/SURVIVOR-EXIT-MASS.md", "results/survivor-exit-mass/replay.json",
        "results/weighted-survivors/verification.json", "results/weighted-survivors/replay.json",
        "results/fibre-prefix-bound/verification.json",
    ];
    let manifest = obj(vec![
        ("verified_at_utc", J::Str(utc_now())),
        ("conjecture_status", s("unresolved")),
        ("new_kernel_theorems", J::Arr(vec![])),
        ("reused_verifications", J::Arr(dependencies)),
        ("written_scope", strs(&[
            "exact exit-mass identity for nested actual survivor sets",
            "known exits divided by a full mass upper bound certify relative loss",
            "integral bounds on unclassified infinite tails",
        ])),
        ("python_scope", strs(&[
            "exact first-floor-entry times for all starts1..2000000",
            "direct replay for all starts1..65536 and recorded extra samples",
            "independent physical first-return certificates for every nonbase table row",
            "exact integer enclosures of weights and tails",
            "128 certificates for full infinite mass contraction, at k=0..126 and128",
            "overlap with every prior complete inverse-cone mass interval",
        ])),
        ("not_proved", strs(&[
            "that a failed sufficient test disproves the actual contraction inequality",
            "infinitely many successful contraction horizons",
            "all-time contraction", "vanishing survivor mass",
            "exclusion of nontrivial positive cycles or divergent positive orbits",
            "the full Collatz conjecture",
        ])),
        ("external_proof_inputs", J::Arr(vec![])),
        ("sha256", J::Obj(files.iter().map(|p| ((*p).to_owned(), J::Str(digest(&root.join(p))))).collect())),
    ]);
    fs::write(out_dir.join("verification.json"), json_text(&manifest) + "\n").unwrap();
    println!("All finite checks passed. No infinite extension is inferred.");
}
