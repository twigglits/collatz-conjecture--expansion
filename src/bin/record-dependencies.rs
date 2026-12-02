//! How the verification records depend on one another, and which of their pins are stale.
//!
//! Rust only; there is no Python counterpart. Reads every `results/*/verification.json` and
//! finds its pins: an entry `"path": "<64 hex digits>"`, or a pair of entries `"x": "path"`
//! and `"x_sha256": "<64 hex digits>"` in one object. A pin is current if the file has that
//! SHA-256 digest today, stale if the file has another digest, and missing if the file does
//! not exist. A record depends on another record if it names that record's path anywhere.
//! Notes of the form `python_..._replaced` are skipped: they quote digests of removed files
//! on purpose.
//!
//! Prints a JSON report: for every record its program (Python, Rust or none found), the
//! records it depends on, the number of records that depend on it directly or through other
//! records, and its stale and missing pins by kind; then an order in which every record comes
//! after the records it depends on; then the pins of records in the other JSON files under
//! `results/` (written reviews, parity records and the like), which no program regenerates.
//! With `--stale` the exit status is 1 if a record pins another record with a digest that the
//! other record does not have today. With `--pinned-by PATH` it prints instead the records that
//! pin the file PATH and whether each pin is current: look at this before a pinned document or
//! source is edited, because the edit makes those pins stale and the verifiers that check them
//! stop. No Collatz proof.

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn is_digest(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// A repository path: no space, not absolute, and either with a `/` or with one of the file
/// endings that the records pin. (Names of theorems have dots too and are not paths.)
fn looks_like_path(s: &str) -> bool {
    const ENDINGS: [&str; 12] = [".md", ".json", ".jsonl", ".lean", ".py", ".rs", ".txt", ".log", ".toml", ".lock", ".olean", ".sh"];
    !s.is_empty() && !s.contains(' ') && !s.starts_with('/') && (s.contains('/') || s == "lean-toolchain" || ENDINGS.iter().any(|e| s.ends_with(e)))
}

/// Collects the pins `(path, digest)` and every string of `value` into `pins` and `strings`.
fn walk(value: &Value, pins: &mut Vec<(String, String)>, strings: &mut Vec<String>) {
    match value {
        Value::Object(map) => {
            for (key, v) in map {
                if key.starts_with("python_") && key.ends_with("replaced") {
                    continue;
                }
                strings.push(key.clone());
                if let Value::String(s) = v {
                    if is_digest(s) && looks_like_path(key) {
                        pins.push((key.clone(), s.clone()));
                    }
                    if let Some(stem) = key.strip_suffix("_sha256") {
                        if let (true, Some(Value::String(path))) = (is_digest(s), map.get(stem)) {
                            if looks_like_path(path) {
                                pins.push((path.clone(), s.clone()));
                            }
                        }
                    }
                }
                walk(v, pins, strings);
            }
        }
        Value::Array(items) => items.iter().for_each(|v| walk(v, pins, strings)),
        Value::String(s) => strings.push(s.clone()),
        _ => {}
    }
}

fn kind(path: &str) -> &'static str {
    if path.starts_with("results/") && path.ends_with("/verification.json") {
        "record"
    } else if path.ends_with(".md") {
        "document"
    } else if path.ends_with(".lean") || path.ends_with(".py") || path.ends_with(".rs") || path == "lean-toolchain" {
        "source"
    } else {
        "other"
    }
}

fn main() {
    let root = root();
    let stale_flag = std::env::args().any(|a| a == "--stale");
    let arguments: Vec<String> = std::env::args().collect();
    let pinned_by = arguments.iter().position(|a| a == "--pinned-by").and_then(|i| arguments.get(i + 1)).cloned();
    let mut pinning: Vec<Value> = Vec::new();
    let mut records: Vec<String> = std::fs::read_dir(root.join("results"))
        .expect("read results")
        .filter_map(|e| e.ok())
        .map(|e| format!("results/{}/verification.json", e.file_name().to_string_lossy()))
        .filter(|p| root.join(p).is_file())
        .collect();
    records.sort();
    let set: BTreeSet<&String> = records.iter().collect();
    let mut digests: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut digest_of = |path: &str| -> Option<String> {
        digests
            .entry(path.to_string())
            .or_insert_with(|| std::fs::read(root.join(path)).ok().map(|b| Sha256::digest(&b).iter().map(|x| format!("{x:02x}")).collect()))
            .clone()
    };
    let mut depends: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut report = Map::new();
    let mut unreadable = Vec::new();
    let mut stale_record_pins = 0usize;
    for record in &records {
        let Ok(value) = serde_json::from_slice::<Value>(&std::fs::read(root.join(record)).unwrap()) else {
            unreadable.push(record.clone());
            continue;
        };
        let (mut pins, mut strings) = (Vec::new(), Vec::new());
        walk(&value, &mut pins, &mut strings);
        pins.sort();
        pins.dedup();
        let deps: BTreeSet<String> = strings.iter().filter(|s| *s != record && set.contains(s)).cloned().collect();
        let (mut stale, mut missing): (BTreeMap<&str, Vec<String>>, Vec<String>) = (BTreeMap::new(), Vec::new());
        for (path, pinned) in &pins {
            if pinned_by.as_deref() == Some(path.as_str()) {
                pinning.push(json!({"record": record, "current": digest_of(path).is_some_and(|now| &now == pinned)}));
            }
            match digest_of(path) {
                None => missing.push(path.clone()),
                Some(now) if &now != pinned => stale.entry(kind(path)).or_default().push(path.clone()),
                Some(_) => {}
            }
        }
        stale_record_pins += stale.get("record").map_or(0, |v| v.len());
        let lane = record.split('/').nth(1).unwrap();
        let python = format!("verify_{}.py", lane.replace('-', "_"));
        let rust = format!("src/bin/verify-{lane}.rs");
        let program = match (root.join(&python).is_file(), root.join(&rust).is_file()) {
            (true, true) => json!({"python": python, "rust": rust}),
            (true, false) => json!({"python": python}),
            (false, true) => json!({"rust": rust}),
            (false, false) => Value::Null,
        };
        report.insert(record.clone(), json!({"program": program, "pins": pins.len(), "stale_pins": stale, "missing_pins": missing, "depends_on": deps}));
        depends.insert(record.clone(), deps);
    }
    if let Some(path) = &pinned_by {
        println!("{}", serde_json::to_string_pretty(&json!({"file": path, "pinned_by": pinning})).unwrap());
        return;
    }
    // the records downstream of each record
    let mut dependents: BTreeMap<&String, Vec<&String>> = BTreeMap::new();
    for (b, deps) in &depends {
        for a in deps {
            dependents.entry(a).or_default().push(b);
        }
    }
    for record in depends.keys() {
        let (mut seen, mut stack): (BTreeSet<&String>, Vec<&String>) = (BTreeSet::new(), vec![record]);
        while let Some(x) = stack.pop() {
            for y in dependents.get(x).into_iter().flatten() {
                if seen.insert(y) {
                    stack.push(y);
                }
            }
        }
        report.get_mut(record).unwrap()["records_downstream"] = json!(seen.len());
    }
    // an order in which every record comes after the records it depends on
    let mut left: BTreeMap<&String, usize> = depends.iter().map(|(b, deps)| (b, deps.iter().filter(|a| depends.contains_key(*a)).count())).collect();
    let mut ready: Vec<&String> = left.iter().filter(|(_, n)| **n == 0).map(|(b, _)| *b).collect();
    let mut order: Vec<&String> = Vec::new();
    while let Some(a) = ready.pop() {
        order.push(a);
        let mut next: Vec<&String> = Vec::new();
        for b in dependents.get(a).into_iter().flatten() {
            let n = left.get_mut(*b).unwrap();
            *n -= 1;
            if *n == 0 {
                next.push(*b);
            }
        }
        next.sort_by(|x, y| y.cmp(x));
        ready.extend(next);
        ready.sort_by(|x, y| y.cmp(x));
    }
    let in_cycles: Vec<&String> = left.iter().filter(|(b, n)| **n > 0 && !order.contains(*b)).map(|(b, _)| *b).collect();
    // pins of records in the other JSON files under results/
    let mut other_files: Vec<PathBuf> = Vec::new();
    let mut stack = vec![root.join("results")];
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "json") && path.file_name().is_some_and(|n| n != "verification.json") {
                other_files.push(path);
            }
        }
    }
    other_files.sort();
    let mut outside = Vec::new();
    for path in &other_files {
        let relative = path.strip_prefix(&root).unwrap().to_string_lossy().to_string();
        if relative.starts_with("results/python-removal/") {
            continue;
        }
        let Ok(bytes) = std::fs::read(path) else { continue };
        if bytes.len() > 20_000_000 {
            continue;
        }
        let Ok(value) = serde_json::from_slice::<Value>(&bytes) else { continue };
        let (mut pins, mut strings) = (Vec::new(), Vec::new());
        walk(&value, &mut pins, &mut strings);
        pins.sort();
        pins.dedup();
        for (pinned_path, pinned) in pins {
            if set.contains(&pinned_path) {
                let current = digest_of(&pinned_path).is_some_and(|now| now == pinned);
                outside.push(json!({"file": relative, "record": pinned_path, "current": current}));
            }
        }
    }
    let with_stale_record_pin = report.values().filter(|v| v["stale_pins"].get("record").is_some()).count();
    let out = json!({
        "records": records.len(), "unreadable": unreadable,
        "records_that_name_another_record": depends.values().filter(|d| !d.is_empty()).count(),
        "records_with_a_stale_pin_of_another_record": with_stale_record_pin,
        "stale_pins_of_records": stale_record_pins,
        "order": order, "records_in_dependency_cycles": in_cycles,
        "pins_of_records_in_other_json_files": outside,
        "by_record": Value::Object(report)});
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
    if stale_flag && stale_record_pins > 0 {
        std::process::exit(1);
    }
}
