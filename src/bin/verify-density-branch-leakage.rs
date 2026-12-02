//! Replays the finite branch counts behind the written density-flow audit: the complete finite
//! forward graph of the ordinary Collatz map from all sources up to each cutoff, the exact
//! parent partition of the distinct-source counts, a direct trajectory replay at the smallest
//! cutoff, and the smallest unused-branch ratios. It first re-hashes the files named by three
//! prior records, then writes results/density-branch-leakage/{replay,verification}.json.
//!
//! It reproduces the output of the Python script `verify_density_branch_leakage.py`.
//! Counts are far below 2^64, so plain `u64` is exact; ratios are reduced with a gcd as
//! `Fraction` does. No Collatz proof: the logarithmic branch criterion remains unproved.

use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const CUTOFFS: [u64; 4] = [4096, 8192, 65536, 524288];
const CYCLE: [u64; 3] = [1, 2, 4];
const SELF_SOURCE: &str = "src/bin/verify-density-branch-leakage.rs";

/// A JSON value that keeps insertion order and prints like `json.dumps(obj, indent=2)`.
enum J {
    Int(u64),
    Bool(bool),
    Float(f64),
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

fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut units = [0u16; 2];
                for u in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{u:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn dump(value: &J, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth + 1);
    let close = "  ".repeat(depth);
    match value {
        J::Int(n) => out.push_str(&n.to_string()),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Float(x) => {
            let text = x.to_string();
            out.push_str(&text);
            if !text.contains('.') {
                out.push_str(".0");
            }
        }
        J::Str(t) => out.push_str(&quote(t)),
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
                out.push_str(&format!("{pad}{}: ", quote(k)));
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

fn ordinary(n: u64) -> u64 {
    if n % 2 == 1 { 3 * n + 1 } else { n / 2 }
}

fn sha_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    sha_hex(&fs::read(path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display())))
}

fn count_hash(counts: &HashMap<u64, u64>) -> String {
    let mut keys: Vec<u64> = counts.keys().copied().collect();
    keys.sort_unstable();
    let mut text = String::new();
    for a in keys {
        if counts[&a] != 0 {
            text.push_str(&format!("{a}:{}\n", counts[&a]));
        }
    }
    sha_hex(text.as_bytes())
}

fn graph_and_order(n_max: u64) -> (HashMap<u64, u64>, Vec<u64>) {
    let mut successors: HashMap<u64, u64> = CYCLE.iter().map(|&n| (n, ordinary(n))).collect();
    for source in 1..=n_max {
        let mut n = source;
        while !successors.contains_key(&n) {
            let next = ordinary(n);
            successors.insert(n, next);
            n = next;
            assert!(successors.len() < 4_000_000, "finite graph budget exceeded");
        }
    }
    assert!(successors.iter().all(|(&n, &next)| n > 0 && successors.contains_key(&next) && next == ordinary(n)));
    let mut indegrees: HashMap<u64, u64> = successors.keys().map(|&n| (n, 0)).collect();
    for next in successors.values() {
        *indegrees.get_mut(next).unwrap() += 1;
    }
    let mut roots: Vec<u64> = indegrees.iter().filter(|&(_, &d)| d == 0).map(|(&n, _)| n).collect();
    roots.sort_unstable();
    let mut queue: VecDeque<u64> = roots.into();
    let mut order = Vec::new();
    while let Some(n) = queue.pop_front() {
        order.push(n);
        let next = successors[&n];
        let d = indegrees.get_mut(&next).unwrap();
        *d -= 1;
        if *d == 0 {
            queue.push_back(next);
        }
    }
    let ordered: HashSet<u64> = order.iter().copied().collect();
    let mut rest: Vec<u64> = successors.keys().filter(|n| !ordered.contains(n)).copied().collect();
    rest.sort_unstable();
    assert_eq!(rest, CYCLE);
    (successors, order)
}

fn aggregate(successors: &HashMap<u64, u64>, order: &[u64], x: u64) -> HashMap<u64, u64> {
    let mut counts: HashMap<u64, u64> = successors.keys().map(|&n| (n, u64::from(n <= x))).collect();
    for &n in order {
        let add = counts[&n];
        *counts.get_mut(&successors[&n]).unwrap() += add;
    }
    assert_eq!(CYCLE.iter().map(|n| counts[n]).sum::<u64>(), x);
    for n in CYCLE {
        counts.insert(n, x);
    }
    counts
}

fn direct_counts(x: u64) -> (HashMap<u64, u64>, u64) {
    let mut counts: HashMap<u64, u64> = HashMap::new();
    let mut steps = 0;
    for source in 1..=x {
        let (mut n, mut seen) = (source, HashSet::new());
        while seen.insert(n) {
            n = ordinary(n);
            steps += 1;
            assert!(seen.len() < 100_000, "unresolved finite trajectory {source}");
        }
        assert!(CYCLE.contains(&n));
        for v in seen {
            *counts.entry(v).or_insert(0) += 1;
        }
    }
    (counts, steps)
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The reduced fraction `other / own` as (numerator, denominator).
fn ratio(other: u64, own: u64) -> (u64, u64) {
    let g = gcd(other, own);
    (other / g, own / g)
}

fn get(counts: &HashMap<u64, u64>, key: u64) -> u64 {
    counts.get(&key).copied().unwrap_or(0)
}

fn ratio_row(b: u64, counts: &HashMap<u64, u64>) -> Vec<(&'static str, J)> {
    let (own, unused) = (counts[&b], 2 * (3 * b + 1));
    let other = get(counts, unused);
    let (num, den) = ratio(other, own);
    vec![
        ("odd_target", J::Int(b)),
        ("used_branch_count", J::Int(own)),
        ("unused_target", J::Int(unused)),
        ("unused_branch_count", J::Int(other)),
        ("ratio_numerator", J::Int(num)),
        ("ratio_denominator", J::Int(den)),
    ]
}

fn ints(values: &[u64]) -> J {
    J::Arr(values.iter().map(|&v| J::Int(v)).collect())
}

fn finite_replay() -> J {
    let started = Instant::now();
    let (graph, order) = graph_and_order(*CUTOFFS.iter().max().unwrap());
    println!("Closed graph: {} vertices; only cycle [1, 2, 4]", graph.len());
    let (direct, direct_steps) = direct_counts(CUTOFFS[0]);
    let (mut comparisons, mut rows) = (0u64, Vec::new());
    for x in CUTOFFS {
        let counts = aggregate(&graph, &order, x);
        if x == CUTOFFS[0] {
            assert!(graph.keys().all(|&a| counts[&a] == get(&direct, a)));
            assert!(direct.keys().all(|a| graph.contains_key(a)));
        }
        for &a in &order {
            let mut total = u64::from(a <= x) + get(&counts, 2 * a);
            if a % 6 == 4 {
                total += get(&counts, (a - 1) / 3);
            }
            assert_eq!(counts[&a], total, "{x} {a}");
            comparisons += 1;
        }
        let mut candidates: Vec<u64> = (3..10000).step_by(2)
            .filter(|&b| b % 3 != 0 && get(&counts, b) * 2000 >= x)
            .collect();
        // Fraction ordering by cross-multiplication, ties by b (the sort is stable).
        let key = |b: u64| (get(&counts, 2 * (3 * b + 1)), counts[&b]);
        candidates.sort_by(|&p, &q| {
            let ((pn, pd), (qn, qd)) = (key(p), key(q));
            (pn * qd).cmp(&(qn * pd)).then(p.cmp(&q))
        });
        let mut witness = ratio_row(3077, &counts);
        witness.push(("merge_target", J::Int(9232)));
        witness.push(("merge_count", J::Int(counts[&9232])));
        assert_eq!(counts[&9232], counts[&3077] + get(&counts, 18464) + u64::from(9232 <= x));
        if x == 524288 {
            assert_eq!((counts[&3077], counts[&18464], counts[&9232]), (206048, 39, 206088));
            assert!(1000 * counts[&18464] < counts[&3077]);
        }
        rows.push(obj(vec![
            ("source_cutoff", J::Int(x)),
            ("target_counts_sha256", J::Str(count_hash(&counts))),
            ("noncycle_parent_partitions", J::Int(order.len() as u64)),
            ("witness", obj(witness)),
            ("ranked_scope", s("Odd 3<=b<10000, 3 not dividing b, with at least X/2000 represented predecessors.")),
            ("smallest_ratios", J::Arr(candidates.iter().take(12).map(|&b| obj(ratio_row(b, &counts))).collect())),
        ]));
        println!("Exact parent partitions passed at cutoff {x}");
    }
    obj(vec![
        ("scope", s("Distinct source counts in complete finite forward graphs; no asymptotic density assertion.")),
        ("source_cutoffs", ints(&CUTOFFS)),
        ("closed_graph_size", J::Int(graph.len() as u64)),
        ("maximum_observed_value", J::Int(*graph.keys().max().unwrap())),
        ("cycle", ints(&CYCLE)),
        ("finite_convergence_scope", J::Str(format!("All positive sources at most {}.", CUTOFFS.iter().max().unwrap()))),
        ("direct_replay_source_cutoff", J::Int(CUTOFFS[0])),
        ("direct_replay_steps", J::Int(direct_steps)),
        ("direct_target_comparisons", J::Int(graph.len() as u64)),
        ("parent_partition_checks", J::Int(comparisons)),
        ("rows", J::Arr(rows)),
        ("elapsed_seconds", J::Float((started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0)),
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
    let out_dir = root.join("results/density-branch-leakage");
    let prior = [
        "results/predecessor-density-flow/verification.json",
        "results/uniform-predecessor-approximation/verification.json",
        "results/finite-path-packing/verification.json",
    ];
    let mut checked = Vec::new();
    for name in prior {
        let text = fs::read_to_string(root.join(name)).unwrap();
        let record: serde_json::Value = serde_json::from_str(&text).unwrap();
        let hashes = record["sha256"].as_object().expect("sha256 map");
        for (source, expected) in hashes {
            assert_eq!(digest(&root.join(source)), expected.as_str().unwrap(), "{name} {source}");
        }
        checked.push((name.to_owned(), J::Int(hashes.len() as u64)));
    }
    let replay = finite_replay();
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(out_dir.join("replay.json"), json_text(&replay) + "\n").unwrap();
    let mut sources = vec![
        SELF_SOURCE, "docs/DENSITY-BRANCH-LEAKAGE.md", "docs/PREDECESSOR-DENSITY-FLOW.md",
        "docs/UNIFORM-PREDECESSOR-APPROXIMATION.md", "docs/DENSITY-TO-POINTWISE.md",
        "docs/FINITE-PATH-PACKING.md", "results/predecessor-density-review/verification.json",
    ];
    sources.extend(prior);
    sources.push("results/density-branch-leakage/replay.json");
    let (closed, parts, direct_cmp) = match &replay {
        J::Obj(items) => {
            let find = |k: &str| match items.iter().find(|(key, _)| key == k).unwrap().1 {
                J::Int(n) => n,
                _ => unreachable!(),
            };
            (find("closed_graph_size"), find("parent_partition_checks"), find("direct_target_comparisons"))
        }
        _ => unreachable!(),
    };
    let result = obj(vec![
        ("verified_at_utc", J::Str(utc_now())),
        ("status", s("passed")),
        ("collatz_status", s("unresolved")),
        ("prior_hashes_validated", J::Obj(checked)),
        ("new_lean_compilation", J::Bool(false)),
        ("new_kernel_theorems", J::Int(0)),
        ("kernel_dependency_scope", s("Previously checked nonperiodic parent partition, validated by the prior record; no new Lean replay.")),
        ("written_scope", J::Arr(vec![
            s("Summability of unused branch densities along a hypothetical divergent orbit."),
            s("A logarithmic relative branch lower bound would exclude divergent orbits; that lower bound is not proved."),
            s("The existing orbit packing estimate makes reciprocal orbit values summable, so an absolute c/a predecessor lower bound gives no contradiction by summing its contributions."),
        ])),
        ("external_review", obj(vec![
            ("url", s("https://arxiv.org/html/2608.27617")),
            ("version", s("arXiv:2608.27617v1, 2026-08-27")),
            ("scope", s("Inspected the claimed program and its remaining condition; no new theorem adopted as an input.")),
        ])),
        ("python_scope", replay),
        ("not_proved", J::Arr(vec![
            s("A positive uniform constant in the logarithmic relative branch estimate."),
            s("Asymptotic density ratios from the finite population ratios."),
            s("Exclusion of divergent orbits or all nontrivial positive cycles."),
        ])),
        ("sha256", J::Obj(sources.iter().map(|p| ((*p).to_owned(), J::Str(digest(&root.join(p))))).collect())),
    ]);
    fs::write(out_dir.join("verification.json"), json_text(&result) + "\n").unwrap();
    println!("{}", json_text(&obj(vec![
        ("status", s("passed")),
        ("closed_graph_size", J::Int(closed)),
        ("parent_partition_checks", J::Int(parts)),
        ("direct_target_comparisons", J::Int(direct_cmp)),
        ("collatz_status", s("unresolved")),
    ])));
}
