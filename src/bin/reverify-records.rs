//! Runs the programs of the verification records in a private copy of the repository and
//! reports which of them still pass. Rust only; there is no Python counterpart. It never
//! writes in the repository itself: everything happens in the directory given with `--copy`.
//!
//!   cargo run --release --locked --bin reverify-records -- --copy DIR --mode MODE [--limit SECONDS]
//!
//! First the repository is copied to DIR (`rsync`, without `target/` and `.git/`) and the Rust
//! programs are built there, so that they work on the copy. The programs of the records are
//! then run; a record's program is `verify_<lane>.py` if that file exists and otherwise the
//! binary `verify-<lane>`, as `record-dependencies` reports it. MODE is one of:
//!
//! - `as-is`: every program is run once against the records exactly as they are in the
//!   repository; `results/` of the copy is put back from the repository after each run, so
//!   that no program sees a record written by another.
//! - `order`: the programs are run in the order that `record-dependencies` prints, in which
//!   every record comes after the records it names, so that each program meets the freshly
//!   written records of the ones before it.
//! - `order-repin`: as `order`, and whenever a record has been written again, every JSON file
//!   under `results/` that no program writes and that contains the old digest of that record
//!   is given the new digest, and so on for files that contain the digest of such a file.
//!   That is what a person would do by hand to the written reviews and to the records that
//!   have no program.
//!
//! Prints a JSON report: for every program its exit status (or `timeout`), its run time and
//! the last line it printed to stderr; and for the two `order` modes the number of stale pins
//! between records before and after. A program gets SECONDS (default 3600) before it is
//! stopped. On this machine `cargo` needs `SDKROOT` in the environment; it is inherited.
//! No Collatz proof.

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn digest(path: &Path) -> Option<String> {
    std::fs::read(path).ok().map(|b| Sha256::digest(&b).iter().map(|x| format!("{x:02x}")).collect())
}

/// Runs a command in `dir` with a time limit. Returns the exit status as text (`0`, `1`, ... or
/// `timeout`), the seconds it took and the last line of its stderr.
fn run(dir: &Path, program: &str, arguments: &[String], limit: u64, tag: &str) -> (String, f64, String) {
    let log = dir.join(format!(".reverify-{tag}.err"));
    let start = Instant::now();
    let mut child = Command::new(program)
        .args(arguments)
        .current_dir(dir)
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(std::fs::File::create(&log).expect("create a log file in the copy"))
        .spawn()
        .unwrap_or_else(|e| panic!("start {program}: {e}"));
    let deadline = start + Duration::from_secs(limit);
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait for the program") {
            break status.code().map_or("killed".to_string(), |c| c.to_string());
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            break "timeout".to_string();
        }
        std::thread::sleep(Duration::from_millis(100));
    };
    let stderr = String::from_utf8_lossy(&std::fs::read(&log).unwrap_or_default()).to_string();
    let _ = std::fs::remove_file(&log);
    let last: String = stderr.lines().last().unwrap_or("").chars().filter(|c| !c.is_control()).take(300).collect();
    (status, (start.elapsed().as_secs_f64() * 10.0).round() / 10.0, last)
}

fn must(dir: &Path, program: &str, arguments: &[&str]) {
    let status = Command::new(program).args(arguments).current_dir(dir).status().unwrap_or_else(|e| panic!("start {program}: {e}"));
    assert!(status.success(), "{program} {arguments:?} failed");
}

fn web(copy: &Path) -> Value {
    let out = Command::new(copy.join("target/release/record-dependencies")).current_dir(copy).output().expect("run record-dependencies in the copy");
    serde_json::from_slice(&out.stdout).expect("the report of record-dependencies")
}

/// The JSON files under `results/` of the copy that no program writes: the records without a
/// program and every JSON file that is not a `verification.json`, except the removal records.
fn hand_written(copy: &Path, report: &Value) -> Vec<String> {
    let mut files: Vec<String> = report["by_record"].as_object().unwrap().iter().filter(|(_, v)| v["program"].is_null()).map(|(k, _)| k.clone()).collect();
    let mut stack = vec![copy.join("results")];
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "json") && path.file_name().is_some_and(|n| n != "verification.json") {
                let relative = path.strip_prefix(copy).unwrap().to_string_lossy().to_string();
                let small = std::fs::metadata(&path).map(|m| m.len() < 20_000_000).unwrap_or(false);
                if small && !relative.starts_with("results/python-removal/") {
                    files.push(relative);
                }
            }
        }
    }
    files.sort();
    files.dedup();
    files
}

fn main() {
    let arguments: Vec<String> = std::env::args().collect();
    let value = |name: &str| arguments.iter().position(|a| a == name).and_then(|i| arguments.get(i + 1)).cloned();
    let (Some(copy), Some(mode)) = (value("--copy"), value("--mode")) else {
        eprintln!("usage: reverify-records --copy DIR --mode as-is|order|order-repin [--limit SECONDS]");
        std::process::exit(2);
    };
    assert!(["as-is", "order", "order-repin"].contains(&mode.as_str()), "unknown mode {mode}");
    let limit: u64 = value("--limit").map_or(3600, |s| s.parse().expect("--limit takes seconds"));
    let root = root();
    std::fs::create_dir_all(&copy).expect("create the copy directory");
    let copy = std::fs::canonicalize(&copy).unwrap();
    assert!(!copy.starts_with(&root) && !root.starts_with(&copy), "the copy must be outside the repository");
    let source = format!("{}/", root.display());
    must(&root, "rsync", &["-a", "--delete", "--exclude", "target", "--exclude", ".git", &source, &format!("{}/", copy.display())]);
    must(&copy, "cargo", &["build", "--release", "--locked", "--bins"]);
    let before = web(&copy);
    let order: Vec<String> = before["order"].as_array().unwrap().iter().map(|v| v.as_str().unwrap().to_string()).collect();
    let hand = if mode == "order-repin" { hand_written(&copy, &before) } else { Vec::new() };
    let mut known: BTreeMap<String, String> = BTreeMap::new();
    for file in order.iter().chain(hand.iter()) {
        if let Some(d) = digest(&copy.join(file)) {
            known.insert(file.clone(), d);
        }
    }
    let mut log = Vec::new();
    let mut repins: Vec<Value> = Vec::new();
    for record in &order {
        let lane = record.split('/').nth(1).unwrap();
        let program = &before["by_record"][record]["program"];
        if program.is_null() {
            continue;
        }
        let (name, arguments) = match program.get("python").and_then(|p| p.as_str()) {
            Some(python) => ("python3".to_string(), vec!["-B".to_string(), python.to_string()]),
            None => (copy.join(format!("target/release/verify-{lane}")).display().to_string(), Vec::new()),
        };
        let (status, seconds, last) = run(&copy, &name, &arguments, limit, lane);
        eprintln!("{lane}: {status} in {seconds} s");
        if mode == "as-is" {
            must(&root, "rsync", &["-a", "--delete", &format!("{}/results/", root.display()), &format!("{}/results/", copy.display())]);
        } else if mode == "order-repin" && status == "0" {
            let mut work = vec![record.clone()];
            while let Some(changed) = work.pop() {
                let (Some(old), Some(new)) = (known.get(&changed).cloned(), digest(&copy.join(&changed))) else { continue };
                if old == new {
                    continue;
                }
                known.insert(changed.clone(), new.clone());
                for file in &hand {
                    if file == &changed {
                        continue;
                    }
                    let path = copy.join(file);
                    let Ok(text) = std::fs::read_to_string(&path) else { continue };
                    if text.contains(&old) {
                        std::fs::write(&path, text.replace(&old, &new)).expect("write a re-pinned file in the copy");
                        repins.push(json!({"file": file, "pinned": changed}));
                        work.push(file.clone());
                    }
                }
            }
        }
        let command: Vec<String> = match program.get("python").and_then(|p| p.as_str()) {
            Some(python) => vec!["python3".into(), "-B".into(), python.into()],
            None => vec![format!("target/release/verify-{lane}")],
        };
        log.push(json!({"record": record, "command": command, "exit": status, "seconds": seconds, "last_stderr_line": if status == "0" { String::new() } else { last }}));
    }
    let passed = log.iter().filter(|e| e["exit"] == "0").count();
    let mut report = json!({
        "mode": mode, "copy": copy.display().to_string(), "limit_seconds": limit,
        "programs_run": log.len(), "passed": passed, "stopped": log.len() - passed,
        "records_without_a_program": order.len() - log.len(),
        "stopped_programs": log.iter().filter(|e| e["exit"] != "0").cloned().collect::<Vec<_>>(),
        "log": log});
    if mode != "as-is" {
        let after = web(&copy);
        report["stale_pins_of_records_before_and_after"] = json!([before["stale_pins_of_records"], after["stale_pins_of_records"]]);
        report["hand_written_files_given_new_digests"] = json!(repins);
    }
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
