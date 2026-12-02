//! Rebuilds and audits the kernel proofs of the first-passage descent count: every theorem of
//! `lean/FirstPassageCount.lean` with its axioms, and exact replays of the kernel statements
//! `class_count`, `transfer_count`, `stage_descent`, `block_word_count`, `chain_count`,
//! `chernoff` and `tail_three_fifths` on actual integers, with the parameters of the explicit
//! chain. The replays restate the theorems; they are not part of the kernel proofs. No assertion
//! here proves the Collatz conjecture. It replaced `verify_first_passage_count.py` and produces
//! the same output.

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-first-passage-count.rs";
const MAIN_ROOTS: [&str; 13] = [
    "class_count", "transfer_count", "stage_descent", "block_word_count", "chain_count",
    "chernoff", "tail_three_fifths", "block_descent", "descent_count", "rate_two",
    "polylog_descent", "million_bits", "ten_thousand_bits",
];
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const PROBES: [&str; 12] = [
    "(List.range 40).map T",
    "(List.range 40).map (iter 7)",
    "(List.range 40).map (odds 9)",
    "(List.range 14).map (atLeast 12)",
    "(List.range 40).map (fun x => fp 16 60 (x + 16))",
    "(List.range 40).map (fun x => iter (fp 16 60 (x + 16)) (x + 16))",
    "(List.range 60).map nxt",
    "chain 70 300 300",
    "bottomOf 70 300 300",
    "total (chain 70 300 300)",
    "cost 20 30 (15, 8)",
    "(List.range 40).map (fun x => bad 30 (4, 1) (x + 16))",
];

/// A JSON object whose keys keep the order given, like a Python dict.
struct Pairs<V>(Vec<(String, V)>);

impl<V: Serialize> Serialize for Pairs<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn sha(path: &Path) -> String {
    let digest = Sha256::digest(fs::read(path).unwrap());
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

/// Python's text mode: universal newlines on decoded output.
fn text_of(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace("\r\n", "\n").replace('\r', "\n")
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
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

fn t(x: u128) -> u128 {
    if x & 1 == 0 { x >> 1 } else { (3 * x + 1) >> 1 }
}

fn iterate(u: u64, mut x: u128) -> u128 {
    for _ in 0..u {
        x = t(x);
    }
    x
}

fn odd_count(u: u64, mut x: u128) -> u64 {
    let mut k = 0;
    for _ in 0..u {
        k += (x & 1) as u64;
        x = t(x);
    }
    k
}

fn first_below(h: u128, fuel: u64, mut x: u128) -> u64 {
    let mut u = 0;
    while u < fuel && x >= h {
        x = t(x);
        u += 1;
    }
    u
}

fn next_scale(sigma: u64) -> u64 {
    (8 * (3 * sigma.saturating_sub(1) / 5 + 1) + 4) / 5
}

fn comb(n: u64, i: u64) -> u128 {
    if i > n {
        return 0;
    }
    let mut c: u128 = 1;
    for j in 0..i {
        c = c * u128::from(n - j) / u128::from(j + 1);
    }
    c
}

fn comb_tail(n: u64, j: u64) -> u128 {
    (j..=n).map(|i| comb(n, i)).sum()
}

fn explicit_chain(m: u64, mut fuel: u64, mut sigma: u64) -> (Vec<[u64; 2]>, u64) {
    let mut stages = Vec::new();
    while fuel > 0 && sigma > m {
        stages.push([sigma, 3 * (sigma - 1) / 5]);
        sigma = next_scale(sigma);
        fuel -= 1;
    }
    (stages, sigma)
}

fn ints(values: impl IntoIterator<Item = u128>) -> Value {
    Value::Array(values.into_iter().map(|v| Value::from(v as i64)).collect())
}

fn probe_values() -> Vec<Value> {
    let (stages, bottom) = explicit_chain(70, 300, 300);
    let bad = |horizon: u64, sigma: u64, k: u64, x: u128| {
        let u = first_below(1u128 << sigma, horizon + 1, x);
        u <= horizon && k < odd_count(sigma - 1, iterate(u, x))
    };
    vec![
        ints((0..40).map(t)),
        ints((0..40).map(|x| iterate(7, x))),
        ints((0..40).map(|x| u128::from(odd_count(9, x)))),
        ints((0..14).map(|j| comb_tail(12, j))),
        ints((0..40).map(|x| u128::from(first_below(16, 60, x + 16)))),
        ints((0..40).map(|x| iterate(first_below(16, 60, x + 16), x + 16))),
        ints((0..60).map(|s| u128::from(next_scale(s)))),
        Value::Array(stages.iter().map(|s| ints(s.iter().map(|&v| u128::from(v)))).collect()),
        Value::from(bottom),
        Value::from(stages.iter().map(|s| s[0] - 1).sum::<u64>()),
        Value::from(((30 * (comb_tail(14, 9) * (2 * (1u128 << 15) + 30 * (1u128 << 20)))) / (2 * (1u128 << 15))) as i64),
        Value::Array((0..40).map(|x| Value::Bool(bad(30, 4, 1, x + 16))).collect()),
    ]
}

/// Lean prints tuples with parentheses; read them as lists, as the Python does.
fn lean_values(stdout: &str) -> Result<Vec<Value>, String> {
    let text = stdout.replace('(', "[").replace(')', "]");
    serde_json::Deserializer::from_str(&text)
        .into_iter::<Value>()
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())
}

/// `^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)` over lines.
fn find_axioms(out: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at <= out.len() {
        if at == 0 || out.as_bytes()[at - 1] == b'\n' {
            if let Some((end, name, raw)) = match_at(out, at) {
                found.push((name, raw));
                at = end.max(at + 1);
                continue;
            }
        }
        at += 1;
    }
    found
}

fn match_at(out: &str, at: usize) -> Option<(usize, String, String)> {
    let rest = out[at..].strip_prefix('\'')?;
    let close = rest.find('\'')?;
    if close == 0 {
        return None;
    }
    let name = &rest[..close];
    let after = rest[close + 1..].strip_prefix(' ')?;
    let consumed = out.len() - after.len();
    if let Some(body) = after.strip_prefix("depends on axioms:") {
        let body = body.trim_start().strip_prefix('[')?;
        let end = body.find(']')?;
        let used = out.len() - body.len() + end + 1;
        Some((used, name.to_string(), body[..end].to_string()))
    } else if after.starts_with("does not depend on any axioms") {
        Some((consumed + "does not depend on any axioms".len(), name.to_string(), String::new()))
    } else {
        None
    }
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    main_roots: [&'static str; 13],
    axioms: Pairs<Vec<String>>,
    native_evaluation: bool,
    definitions_probed: usize,
    elapsed_seconds: f64,
}

fn run_lean(lean: &str, file: &Path, cwd: &Path, tmp: &Path) -> Result<std::process::Output, String> {
    Command::new(lean)
        .arg(file)
        .current_dir(cwd)
        .env_clear()
        .env("LEAN_PATH", tmp)
        .env("PATH", "/usr/bin:/bin")
        .output()
        .map_err(|e| e.to_string())
}

fn kernel(root: &Path, out: &Path, lean: &str, threads: u32) -> Kernel {
    let version = Command::new(lean).arg("--version").output().expect("lean --version");
    assert!(version.status.success());
    let version = text_of(&version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT));
    let source_path = root.join("lean/FirstPassageCount.lean");
    let source = fs::read_to_string(&source_path).unwrap();
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let mut roots: Vec<String> = Vec::new();
    for line in source.split('\n') {
        if let Some(rest) = line.strip_prefix("theorem ") {
            let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
            if !name.is_empty() {
                roots.push(name);
            }
        }
    }
    let unique: std::collections::BTreeSet<&String> = roots.iter().collect();
    assert!(roots.len() == unique.len() && MAIN_ROOTS.iter().all(|m| unique.contains(&m.to_string())));
    let start = Instant::now();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let tmp = env::temp_dir().join(format!("first-passage-count-{:x}{:x}", std::process::id(), nanos));
    fs::DirBuilder::new().mode(0o700).create(&tmp).unwrap();
    let inner = check_in(root, out, lean, threads, &source_path, &roots, &tmp);
    fs::remove_dir_all(&tmp).unwrap();
    let axioms = inner.unwrap_or_else(|message| {
        eprintln!("{message}");
        std::process::exit(1)
    });
    let elapsed = (start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0;
    Kernel {
        version,
        roots: roots.len(),
        main_roots: MAIN_ROOTS,
        axioms: Pairs(axioms),
        native_evaluation: false,
        definitions_probed: PROBES.len(),
        elapsed_seconds: elapsed,
    }
}

fn check_in(
    root: &Path, out: &Path, lean: &str, threads: u32, source: &Path, roots: &[String], tmp: &Path,
) -> Result<Vec<(String, Vec<String>)>, String> {
    let build = Command::new(lean)
        .arg("-j")
        .arg(threads.to_string())
        .arg("-o")
        .arg(tmp.join("FirstPassageCount.olean"))
        .arg(source)
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    let build_text = text_of(&build.stdout) + &text_of(&build.stderr);
    if !build.status.success() || !build_text.trim().is_empty() {
        return Err(format!("the Lean build failed: {build_text}"));
    }
    let audit = tmp.join("Audit.lean");
    let mut text = String::from("import FirstPassageCount\n");
    for name in roots {
        text += &format!("#print axioms FirstPassageCount.{name}\n");
    }
    for name in MAIN_ROOTS {
        text += &format!("#check @FirstPassageCount.{name}\n");
    }
    fs::write(&audit, text).unwrap();
    let result = run_lean(lean, &audit, tmp, tmp)?;
    let stdout = text_of(&result.stdout);
    if !result.status.success() || !result.stderr.is_empty() {
        return Err(format!("the audit failed: {stdout}{}", text_of(&result.stderr)));
    }
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in find_axioms(&stdout) {
        let mut used: Vec<String> = raw
            .replace('\n', " ")
            .split(',')
            .map(|a| a.trim().to_string())
            .filter(|a| !a.is_empty())
            .collect();
        used.sort();
        let key = name.rsplit('.').next().unwrap().to_string();
        match axioms.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = used,
            None => axioms.push((key, used)),
        }
    }
    let keys: std::collections::BTreeSet<&String> = axioms.iter().map(|(k, _)| k).collect();
    let wanted: std::collections::BTreeSet<&String> = roots.iter().collect();
    assert!(keys == wanted);
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    // The definitions, evaluated by Lean and compared with Rust below. This is an interpreter
    // run, outside the kernel: it tests what the definitions mean.
    let probe = tmp.join("Probe.lean");
    let mut text = String::from("import FirstPassageCount\nopen FirstPassageCount\n");
    for expr in PROBES {
        text += &format!("#eval {expr}\n");
    }
    fs::write(&probe, text).unwrap();
    let values = run_lean(lean, &probe, tmp, tmp)?;
    if !values.status.success() || !values.stderr.is_empty() {
        return Err(format!("the probe failed: {}", text_of(&values.stderr)));
    }
    let evaluated = lean_values(&text_of(&values.stdout))?;
    assert!(evaluated == probe_values(), "{evaluated:?}");
    fs::write(out.join("axioms.txt"), stdout).unwrap();
    Ok(axioms)
}

/// The recursion `atLeast` of the Lean file.
fn at_least(length: usize, j: usize) -> u128 {
    let mut table = vec![vec![0u128; j + 2]; length + 1];
    for big in 0..=length {
        table[big][0] = 1u128 << big;
        for small in 1..j + 2 {
            table[big][small] = if big == 0 { 0 } else { table[big - 1][small] + table[big - 1][small - 1] };
        }
    }
    table[length][j]
}

#[derive(Serialize)]
struct Classes {
    max_height: u32,
    classes: u64,
    target_horizon_pairs: u64,
}

/// `class_count` at every time up to the first passage, and `transfer_count`.
fn class_and_transfer(max_height: u32) -> Classes {
    let (mut classes, mut pairs) = (0, 0);
    for s in 4..=max_height {
        for mu in 2..s {
            let h: u128 = 1 << mu;
            let mut by_class: HashMap<(u64, u128), u128> = HashMap::new();
            let mut passages: BTreeMap<u128, BTreeMap<u64, u128>> = BTreeMap::new();
            for x in (1u128 << (s - 1))..(1u128 << s) {
                let (mut y, mut u) = (x, 0u64);
                while y >= h && u128::from(u) < h {
                    y = t(y);
                    u += 1;
                    *by_class.entry((u, y)).or_default() += 1;
                    if y < h {
                        *passages.entry(y).or_default().entry(u).or_default() += 1;
                    }
                }
            }
            for (&(u, _), &size) in &by_class {
                assert!(2 * h * size <= 2 * h + u128::from(u) * (1u128 << s)); // class_count
                classes += 1;
            }
            for times in passages.values() {
                let mut count = 0;
                for (&u, &c) in times {
                    count += c;
                    let horizon = u128::from(u);
                    assert!(2 * h * count <= horizon * (2 * h + horizon * (1u128 << s)));
                    pairs += 1;
                }
            }
        }
    }
    Classes { max_height, classes, target_horizon_pairs: pairs }
}

#[derive(Serialize)]
struct Stages {
    max_length: usize,
    starts: u64,
    pascal_lengths: u32,
}

/// `stage_descent` with the least admissible height, and `block_word_count`.
fn stage_and_words(max_length: usize) -> Stages {
    let mut starts = 0;
    for length in 1..=max_length {
        let mut tally = vec![0u128; length + 1];
        for y in (1u128 << length)..(2u128 << length) {
            let (mut z, mut k, mut low) = (y, 0usize, y);
            for _ in 0..length {
                k += (z & 1) as usize;
                z = t(z);
                low = low.min(z);
            }
            assert!(low < 3u128.pow(k as u32 + 1)); // stage_descent
            tally[k] += 1;
            starts += 1;
        }
        for j in 0..length + 2 {
            assert!(tally.iter().skip(j).sum::<u128>() == at_least(length, j));
        }
    }
    for length in 0..=64usize {
        for j in 0..length + 3 {
            assert!(at_least(length, j) == comb_tail(length as u64, j as u64));
        }
    }
    Stages { max_length, starts, pascal_lengths: 65 }
}

#[derive(Serialize)]
struct Row {
    zeta: &'static str,
    stages: Vec<[u64; 2]>,
    bottom: u64,
    horizon: u64,
    survivors: u64,
    bound: u128,
}

#[derive(Serialize)]
struct Chains {
    max_height: u64,
    chains: u64,
    rows: Vec<Row>,
}

/// `chain_count` on every start of a block, for the chains used in the note.
fn chain_replay(max_height: u64) -> Chains {
    let (mut checked, mut rows) = (0, Vec::new());
    // zeta = 1/100 and 1/20: floor((1/2 + zeta) * (sigma - 1)) is floor(num * (sigma - 1) / den).
    for (zeta, num, den) in [("1/100", 51u64, 100u64), ("1/20", 11, 20)] {
        for s in 8..=max_height {
            let (mut stages, mut sigma) = (Vec::new(), s);
            loop {
                let k = num * (sigma - 1) / den;
                let mut nxt = (k as f64 * 3f64.log2()).ceil() as u64 + 2;
                while 4 * 3u128.pow(k as u32) > 1u128 << nxt {
                    nxt += 1;
                }
                if !(2 <= nxt && nxt < sigma) {
                    break;
                }
                stages.push([sigma, k]);
                sigma = nxt;
            }
            if stages.is_empty() {
                continue;
            }
            let bottom = sigma;
            let horizon: u64 = stages.iter().map(|v| v[0] - 1).sum();
            if stages[1..].iter().any(|v| u128::from(horizon) > 1u128 << v[0]) {
                continue;
            }
            let mut survivors = 0;
            for x in (1u128 << (s - 1))..(1u128 << s) {
                let (mut y, mut alive) = (x, true);
                for _ in 0..horizon {
                    y = t(y);
                    if y < 1u128 << bottom {
                        alive = false;
                        break;
                    }
                }
                survivors += u64::from(alive);
            }
            let hz = u128::from(horizon);
            let bound = at_least(s as usize - 1, stages[0][1] as usize + 1)
                + stages[1..]
                    .iter()
                    .map(|&[v, k]| {
                        (hz * (at_least(v as usize - 1, k as usize + 1) * (2 * (1u128 << v) + hz * (1u128 << s))))
                            / (2 * (1u128 << v))
                    })
                    .sum::<u128>();
            assert!(u128::from(survivors) <= bound); // chain_count
            checked += 1;
            if s == max_height {
                rows.push(Row { zeta, stages, bottom, horizon, survivors, bound });
            }
        }
    }
    Chains { max_height, chains: checked, rows }
}

#[derive(Serialize)]
struct Polylog {
    #[serde(rename = "A")]
    power: u32,
    log2_s: u32,
    least_m: u32,
}

#[derive(Serialize)]
struct Explicit {
    max_length: usize,
    chernoff_cases: u64,
    max_scale: u64,
    explicit_chains: u64,
    polylog_examples: Vec<Polylog>,
    float_rate_bits_per_bit: f64,
    float_least_height_with_nonvacuous_bound: u64,
}

fn big(n: u128) -> BigUint {
    BigUint::from(n)
}

/// `chernoff`, `tail_three_fifths`, `pow3_le`, and the explicit chain.
fn explicit_parameters(max_length: usize, max_scale: u64) -> Explicit {
    let two = |e: u64| BigUint::from(2u8).pow(e as u32);
    let mut tails = 0;
    for length in 0..=max_length {
        for (p, q) in [(3u32, 2u32), (2, 1), (1, 1), (7, 3)] {
            for j in 0..=length {
                assert!(
                    big(at_least(length, j)) * BigUint::from(p).pow(j as u32) * BigUint::from(q).pow((length - j) as u32)
                        <= BigUint::from(p + q).pow(length as u32)
                );
                tails += 1;
            }
        }
        assert!(
            big(at_least(length, 3 * length / 5 + 1)) * BigUint::from(3456u32).pow((length / 5) as u32)
                <= BigUint::from(3u8) * two(length as u64) * BigUint::from(3125u32).pow((length / 5) as u32)
        );
    }
    let nxt = |sigma: u64| (8 * (3 * (sigma - 1) / 5 + 1) + 4) / 5;
    for j in 0..4 * max_scale {
        assert!(BigUint::from(3u8).pow(j as u32) <= two((8 * j + 4) / 5));
    }
    let mut chains = 0;
    for sigma in 1..=max_scale {
        assert!(BigUint::from(3u8) * BigUint::from(3u8).pow((3 * (sigma - 1) / 5) as u32) <= two(nxt(sigma)));
        assert!(25 * nxt(sigma) <= 24 * sigma + 36);
        assert!(sigma < 37 || nxt(sigma) < sigma);
    }
    for m in [70u64, 71, 100, 333] {
        for start in (m + 1..=max_scale).step_by(7) {
            let (mut sigma, mut total, mut stages) = (start, 0, 0);
            while sigma > m {
                total += sigma - 1;
                stages += 1;
                sigma = nxt(sigma);
            }
            assert!(total <= 50 * start && stages <= start && sigma <= m);
            chains += 1;
        }
    }
    for b in 0..400u32 {
        assert!(two(u64::from(b / 7)) * BigUint::from(3125u32).pow(b) <= BigUint::from(3456u32).pow(b)); // rate_two
    }
    for scale in 1..2000u128 {
        assert!(3 * (1 + scale * (50 * scale).pow(2)) <= 7503 * scale.pow(3)); // cubic_bound
    }
    // least thresholds admitted by `polylog_descent`, for illustration
    let mut polylog = Vec::new();
    for (power, bits) in [(1u32, 20u32), (1, 40), (2, 20)] {
        let scale = two(u64::from(bits));
        let mut m = 70u32;
        while BigUint::from(7503u32) * scale.pow(power + 3) > two(u64::from(m / 35)) {
            m += 1;
        }
        assert!(BigUint::from(m) <= scale);
        polylog.push(Polylog { power, log2_s: bits, least_m: m });
    }
    // the numerical hypotheses of the two instances with numeral parameters
    assert!(BigUint::from(7503u32) * BigUint::from(3255u32 + 1045321).pow(4) <= two(3255 / 35) && 3255 + 1045321 == 1 << 20);
    assert!(50 * (1u64 << 20) == 52428800 && 50 * 10000 <= 1u128 << 127);
    let weight = BigUint::from(3u8) * (BigUint::from(1u8) + BigUint::from(10000u32) * BigUint::from(500000u32).pow(2))
        * BigUint::from(3125u32).pow(1000);
    let rate = BigUint::from(3456u32).pow(1000);
    assert!(&weight * two(92) <= rate && rate < &weight * two(93));
    let rho = 3125.0_f64 / 3456.0;
    let mut height = 71u64;
    while 3.0 * (1 + height * (50 * height).pow(2)) as f64 * rho.powf(((height - 1) / 5) as f64) >= 1.0 {
        height += 1;
    }
    Explicit {
        max_length,
        chernoff_cases: tails,
        max_scale,
        explicit_chains: chains,
        polylog_examples: polylog,
        float_rate_bits_per_bit: -rho.log2() / 5.0,
        float_least_height_with_nonvacuous_bound: height,
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    kernel: Kernel,
    classes: Classes,
    stages: Stages,
    chains: Chains,
    explicit: Explicit,
    sha256: Pairs<String>,
    verified_at_utc: String,
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/first-passage-count");
    let (mut lean_arg, mut threads) = (None, 16u32);
    let (mut max_height, mut max_length, mut chain_height) = (13u32, 15usize, 15u64);
    let mut args = env::args().skip(1);
    while let Some(flag) = args.next() {
        let value = args.next().expect("a flag needs a value");
        match flag.as_str() {
            "--lean" => lean_arg = Some(value),
            "--threads" => threads = value.parse().unwrap(),
            "--max-height" => max_height = value.parse().unwrap(),
            "--max-length" => max_length = value.parse().unwrap(),
            "--chain-height" => chain_height = value.parse().unwrap(),
            _ => panic!("unknown argument {flag}"),
        }
    }
    let pin = fs::read_to_string(root.join("lean-toolchain")).unwrap().trim().replace('/', "--").replace(':', "---");
    let lean = lean_arg.unwrap_or_else(|| {
        let home = env::var("HOME").unwrap();
        format!("{home}/.elan/toolchains/{pin}/bin/lean")
    });
    fs::create_dir_all(&out).unwrap();
    let parent: Value =
        serde_json::from_str(&fs::read_to_string(root.join("results/power-saving-descent/verification.json")).unwrap()).unwrap();
    assert!(parent["status"] == "passed");
    for (path, digest) in parent["sha256"].as_object().unwrap() {
        assert!(Value::String(sha(&root.join(path))) == *digest, "{path}");
    }
    let kernel = kernel(&root, &out, &lean, threads);
    let classes = class_and_transfer(max_height);
    let stages = stage_and_words(max_length);
    let chains = chain_replay(chain_height);
    let explicit = explicit_parameters(120, 1500);
    let paths = [
        "lean/FirstPassageCount.lean",
        SELF_PATH,
        "docs/FIRST-PASSAGE-COUNT.md",
        "results/first-passage-count/axioms.txt",
        "results/power-saving-descent/verification.json",
    ];
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel proofs of the first-passage transfer, the one-stage lemma, the chain \
                and an explicit descent count, with exact replays of the intermediate \
                statements on actual integers. The explicit count is vacuous at every \
                enumerable height and is not replayed. The asymptotic corollaries are \
                written mathematics.",
        kernel,
        classes,
        stages,
        chains,
        explicit,
        sha256: Pairs(paths.iter().map(|p| (p.to_string(), sha(&root.join(p)))).collect()),
        verified_at_utc: utc_now(),
    };
    fs::write(out.join("verification.json"), json_text(&report) + "\n").unwrap();
    println!(
        "{{\n  \"status\": \"passed\",\n  \"kernel_roots\": {},\n  \"classes\": {},\n  \"stage_starts\": {},\n  \"chains\": {}\n}}",
        report.kernel.roots, report.classes.classes, report.stages.starts, report.chains.chains
    );
}
