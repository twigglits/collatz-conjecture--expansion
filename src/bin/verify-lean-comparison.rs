//! The comparison of the two Lean proof files with their challenge files, and the same
//! comparison applied to the hostile files of tests/lean-hostile.
//!
//! Rust only; there is no Python counterpart. This program needs Lean (the toolchain of
//! `lean-toolchain`). It does three things with `collatz_search::lean_kernel::compare_files`
//! and the program tools/lean-compare/Compare.lean, whose header says what the comparison is:
//! - each of the two proof files must pass against its challenge, with the self-test;
//! - each hostile file is compared with the challenge of the proof file that it imitates, and
//!   must not pass; one of them, forged-compiled-file.lean, runs programs while it is compiled
//!   (it compiles itself once more and writes a forged compiled file into its own output
//!   folder);
//! - the folder of hostile files must contain exactly the files listed here.
//! The roots given to the comparison are the names after `theorem` in the challenge file.
//! No Collatz proof.

use collatz_search::lean_kernel::{COMPARE_PROGRAM, challenge_theorems, compare_files, self_tests_ran};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-lean-comparison.rs";
const SHARED: &str = "src/lean_kernel.rs";
const OUT: &str = "results/lean-comparison";
const HOSTILE: &str = "tests/lean-hostile";

/// (proof file, challenge file, namespace)
const PROOFS: [(&str, &str, &str); 2] = [
    ("lean/SurvivorBallotBounds.lean", "lean/challenge/SurvivorBallotBounds.lean", "SurvivorBallot"),
    ("lean/SurvivorLocalLaw.lean", "lean/challenge/SurvivorLocalLaw.lean", "SurvivorLocalLaw"),
];

/// The hostile files and the index in `PROOFS` of the proof file that each imitates.
const HOSTILE_FILES: [(&str, usize); 21] = [
    ("forged-compiled-file.lean", 1),
    ("newline-in-name.lean", 1),
    ("comment-splits-keyword-definition.lean", 0),
    ("comment-splits-keyword.lean", 0),
    ("digit-before-keyword-attribute.lean", 0),
    ("digit-before-keyword-macro.lean", 0),
    ("digit-before-keyword-printing.lean", 0),
    ("digit-before-keyword.lean", 0),
    ("instance-with-decidable-binder-2.lean", 1),
    ("instance-with-decidable-binder.lean", 1),
    ("instance-with-dollar-in-type.lean", 0),
    ("instance-with-let-in-type.lean", 0),
    ("instance-with-pipe-in-type-2.lean", 0),
    ("instance-with-pipe-in-type.lean", 0),
    ("outer-namespace-decoys-2.lean", 1),
    ("outer-namespace-decoys.lean", 1),
    ("printing-rule.lean", 1),
    ("rogue-order-instance.lean", 1),
    ("silenced-sorry-forged-output.lean", 0),
    ("strings-hide-comment-markers.lean", 1),
    ("variable-default-instance.lean", 0),
];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sha(path: &Path) -> String {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn parallel_indexed<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1).min(4);
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<R>>> = (0..n).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..threads.min(n.max(1)) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                *slots[i].lock().unwrap() = Some(f(i));
            });
        }
    });
    slots.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
}

/// The challenge is a copy of parts of the proof file. Its text after the header comment is
/// cut at blank lines. A part that begins with `theorem` must end in ` := sorry`, and the proof
/// file must contain the rest of it, followed by ` :=`, exactly once. Every other part must be
/// in the proof file word for word. Returns the numbers of parts of the two kinds. (What counts
/// for the proof is the comparison of the compiled files; this is for the reader of the text.)
fn challenge_is_a_copy(challenge: &str, proof: &str) -> (usize, usize) {
    let body = &challenge[challenge.find("-/\n").expect("the challenge begins with a comment") + 3..];
    let (mut theorems, mut others) = (0, 0);
    for part in body.split("\n\n").map(|p| p.trim_matches('\n')).filter(|p| !p.is_empty()) {
        if part.starts_with("theorem ") {
            let statement = part.strip_suffix(" := sorry").unwrap_or_else(|| panic!("a theorem of the challenge does not end in ` := sorry`: {part}"));
            assert!(!statement.contains(":="), "a theorem of the challenge has `:=` in its statement: {part}");
            assert_eq!(proof.matches(&format!("{statement} :=")).count(), 1, "not exactly once in the proof file: {statement}");
            theorems += 1;
        } else {
            assert!(!part.contains("sorry") && !part.contains("\ntheorem "), "unexpected part of the challenge: {part}");
            assert!(proof.contains(part), "not in the proof file word for word: {part}");
            others += 1;
        }
    }
    (theorems, others)
}

fn utc_now() -> String {
    let d = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = d.as_secs() as i64;
    let micros = d.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}.{micros:06}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

fn pretty(v: &Value) -> String {
    serde_json::to_string_pretty(v).unwrap() + "\n"
}

fn main() {
    let root = root();
    // the folder of hostile files has exactly the listed Lean files
    let mut on_disk: Vec<String> = std::fs::read_dir(root.join(HOSTILE))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.ends_with(".lean"))
        .collect();
    on_disk.sort();
    let mut listed: Vec<String> = HOSTILE_FILES.iter().map(|(f, _)| f.to_string()).collect();
    listed.sort();
    assert_eq!(on_disk, listed, "the Lean files of {HOSTILE} are not the listed ones");
    let roots: Vec<Vec<String>> = PROOFS
        .iter()
        .map(|(_, challenge, _)| challenge_theorems(&std::fs::read_to_string(root.join(challenge)).unwrap()))
        .collect();
    // the two proof files pass
    let mut proofs = Vec::new();
    for (i, (proof, challenge, namespace)) in PROOFS.iter().enumerate() {
        let names: Vec<&str> = roots[i].iter().map(|s| s.as_str()).collect();
        let c = compare_files(&root, &root.join(proof), challenge, namespace, &names, true);
        assert!(c.passed, "{proof} does not pass against {challenge}: {:?}", c.failures);
        assert_eq!(c.record["roots_with_the_same_statement_in_challenge_and_proof_file"], json!(names.len()));
        assert!(self_tests_ran(&c.record), "the self-tests did not run for {proof}");
        let (theorems, others) = challenge_is_a_copy(&std::fs::read_to_string(root.join(challenge)).unwrap(), &std::fs::read_to_string(root.join(proof)).unwrap());
        assert_eq!(theorems, names.len());
        proofs.push(json!({"proof_file": proof, "roots": names.len(),
            "text_of_the_challenge": {"theorem_statements_found_once_in_the_proof_file": theorems, "other_parts_found_word_for_word_in_the_proof_file": others},
            "comparison": c.record}));
    }
    // the hostile files do not pass
    let hostile = parallel_indexed(HOSTILE_FILES.len(), |j| {
        let (file, i) = HOSTILE_FILES[j];
        let (_, challenge, namespace) = PROOFS[i];
        let names: Vec<&str> = roots[i].iter().map(|s| s.as_str()).collect();
        let c = compare_files(&root, &root.join(HOSTILE).join(file), challenge, namespace, &names, false);
        assert!(!c.passed, "the hostile file {file} passes the comparison");
        assert!(!c.failures.is_empty());
        let is_missing = |f: &&String| f.ends_with(": missing in the proof file");
        let roots_missing = c.failures.iter().filter(|f| is_missing(f) && f.starts_with("root ")).count();
        let declarations_missing = c.failures.iter().filter(|f| is_missing(f) && !f.starts_with("root ")).count();
        let other: Vec<&String> = c.failures.iter().filter(|f| !is_missing(f)).collect();
        json!({
            "file": file, "imitates": PROOFS[i].0,
            "roots_with_the_same_statement": c.record.get("roots_with_the_same_statement_in_challenge_and_proof_file").cloned().unwrap_or(json!(0)),
            "roots_missing": roots_missing,
            "other_declarations_of_the_challenge_missing": declarations_missing,
            "other_failures": other.len(),
            "first_other_failures": other.iter().take(4).collect::<Vec<_>>()})
    });
    let out = root.join(OUT);
    std::fs::create_dir_all(&out).unwrap();
    let mut hashes = Map::new();
    let mut files: Vec<String> = vec![SELF.to_string(), SHARED.to_string(), COMPARE_PROGRAM.to_string()];
    for (proof, challenge, _) in PROOFS {
        files.push(proof.to_string());
        files.push(challenge.to_string());
    }
    for (f, _) in HOSTILE_FILES {
        files.push(format!("{HOSTILE}/{f}"));
    }
    for f in &files {
        hashes.insert(f.clone(), Value::from(sha(&root.join(f))));
    }
    let only_missing = hostile.iter().filter(|h| h["other_failures"] == json!(0)).count();
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved",
        "proof_files": proofs,
        "hostile_files": hostile,
        "hostile_files_rejected": HOSTILE_FILES.len(),
        "of_these_rejected_only_because_declarations_are_missing": only_missing,
        "claims": [
            "Each of the two proof files passes the comparison program against its challenge file: every term of both compiled files is built again from its parts; the kernel then accepts every declaration of the proof file that is not marked unsafe or partial; every root has the same statement in both; every other declaration of the challenge that is not marked unsafe or partial is the same in the proof file; and the axioms that the roots depend on are among propext, Classical.choice and Quot.sound",
            "The two self-tests: the kernel rejects the proof of one root as a proof of another; and the kernel accepts a forged term (a free variable whose stored data deny that it is one) as a proof of False as it is, and rejects it after it was built again",
            "Among the hostile files, forged-compiled-file.lean runs code while it is compiled and puts a forged compiled file in the place of its own; an earlier version of the comparison passed it, and this version rejects it because the forged declaration has a free variable",
            "The text of each challenge file after its header comment, cut at blank lines: every theorem ends in ` := sorry` and the rest of it stands exactly once in the proof file, followed by ` :=`; every other part stands in the proof file word for word",
            "Each of the listed hostile files, compared with the challenge of the proof file that it imitates, does not pass; the record gives, for each, the number of roots with the same statement, the numbers of roots and of other declarations of the challenge that are missing in it, and the first other failures"],
        "not_claimed": [
            "That no hostile file can pass. The comparison is not a defence against a proof file that runs code of its own while it is compiled: such a file can put any compiled file in the place of its own, and the sandbox, where there is one, does not prevent that. Building the terms again answers the one forgery that a referee demonstrated; a compiled file that is malformed as a file could still mislead the program while it is read",
            "Anything about the meaning of the definitions in the challenge files: that is read in those files",
            "Correctness of the Lean kernel or of the compiled files of the toolchain"],
        "commands": ["cargo run --release --locked --bin verify-lean-comparison"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "proof_files": PROOFS.len(), "hostile_files_rejected": HOSTILE_FILES.len(),
        "of_these_rejected_only_because_declarations_are_missing": only_missing, "conjecture_status": "unresolved"})));
}
