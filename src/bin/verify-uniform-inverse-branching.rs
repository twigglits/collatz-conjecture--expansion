//! Replays the synchronized inverse trees of the shortcut map with exact
//! integers, then builds their universal Lean proofs from scratch and writes
//! the replay, the Lean logs and a verification manifest. It replaced
//! `verify_uniform_inverse_branching.py` and produces the same output.

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

type Res<T> = Result<T, Box<dyn std::error::Error>>;

const OFFSETS: [(u32, [u32; 2]); 6] = [
    (1, [16, 20]),
    (2, [32, 40]),
    (4, [80, 85]),
    (5, [104, 106]),
    (7, [148, 149]),
    (8, [160, 170]),
];

fn offsets(residue: u32) -> [u32; 2] {
    OFFSETS
        .iter()
        .find(|(r, _)| *r == residue)
        .expect("residue is a unit mod 9")
        .1
}

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn endpoint(n: &BigUint, k: u32) -> (u32, BigUint) {
    let (mut weight, mut n) = (0, n.clone());
    for _ in 0..k {
        if n.bit(0) {
            weight += 1;
            n = (n * 3u32 + 1u32) >> 1u32;
        } else {
            n >>= 1u32;
        }
    }
    (weight, n)
}

fn children(a: &BigUint) -> Vec<BigUint> {
    // Derive independently from the inverse equation, rather than the table.
    let mut result = Vec::new();
    for e in 1..=6u32 {
        let t = a << e;
        if &t % 3u32 == big(1) && &t % 9u32 != big(1) {
            result.push(((t - 1u32) << (6 - e)) / 3u32);
        }
    }
    result.sort();
    let residue: u32 = (a % 9u32).try_into().unwrap();
    let base = (a / 9u32) * 192u32;
    let expected: Vec<BigUint> = offsets(residue).iter().map(|&d| &base + d).collect();
    assert_eq!(result, expected);
    assert_eq!(result.iter().collect::<HashSet<_>>().len(), 2);
    for n in &result {
        assert!(n > a && *a > big(0) && n % 3u32 != big(0));
        assert!(n * 3u32 < a * 64u32);
        assert_eq!(endpoint(n, 6), (1, a.clone()));
    }
    result
}

#[derive(Serialize)]
struct Summary {
    all_checks_passed: bool,
    single_root_checks: usize,
    tree_roots: usize,
    max_tree_depth: u32,
    leaf_checks: u64,
}

#[derive(Serialize)]
struct TreeRecord {
    root: String,
    depth: u32,
    leaves: usize,
    maximum_bits: u64,
}

#[derive(Serialize)]
struct Replay {
    #[serde(flatten)]
    summary: Summary,
    records: Vec<TreeRecord>,
}

fn replay() -> Replay {
    let mut roots: Vec<BigUint> = (1..=10000u64).filter(|a| a % 3 != 0).map(big).collect();
    let mut large_roots = Vec::new();
    for bits in [128u32, 1024] {
        for (r, _) in OFFSETS {
            large_roots.push((((big(1) << bits) + 17u32) * 9u32) + r);
        }
    }
    roots.extend(large_roots.iter().cloned());
    for a in &roots {
        children(a);
    }
    let mut leaf_checks = 0;
    let mut records = Vec::new();
    let tree_roots: Vec<BigUint> = OFFSETS
        .iter()
        .map(|(r, _)| big(*r as u64))
        .chain(large_roots)
        .collect();
    for a in &tree_roots {
        let mut level = vec![a.clone()];
        for h in 0..=10u32 {
            assert_eq!(level.len(), 1usize << h);
            assert_eq!(level.iter().collect::<HashSet<_>>().len(), level.len());
            let (three_h, sixty_four_h) = (BigUint::from(3u32).pow(h), BigUint::from(64u32).pow(h));
            for n in &level {
                assert!(*n > big(0) && n % 3u32 != big(0) && endpoint(n, 6 * h) == (h, a.clone()));
                assert!(&three_h * n <= &sixty_four_h * a);
                if *a < three_h {
                    assert!(*n < (big(1) << (6 * h)));
                }
                leaf_checks += 1;
            }
            records.push(TreeRecord {
                root: a.to_string(),
                depth: h,
                leaves: level.len(),
                maximum_bits: level.iter().max().unwrap().bits(),
            });
            if h < 10 {
                level = level.iter().flat_map(children).collect();
            }
        }
    }
    Replay {
        summary: Summary {
            all_checks_passed: true,
            single_root_checks: roots.len(),
            tree_roots: tree_roots.len(),
            max_tree_depth: 10,
            leaf_checks,
        },
        records,
    }
}

#[derive(Serialize)]
struct LeanCommand {
    command: Vec<String>,
    returncode: i32,
    log: String,
}

struct Digests(Vec<(String, String)>);

impl Serialize for Digests {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut map = s.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_version: String,
    kernel_scope: [&'static str; 4],
    written_corollaries: [&'static str; 4],
    not_proved: [&'static str; 3],
    replay_summary: Summary,
    commands: Vec<LeanCommand>,
    sha256: Digests,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let d = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (d.as_secs() as i64, d.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + (month <= 2) as i64;
    let frac = if micros == 0 {
        String::new()
    } else {
        format!(".{micros:06}")
    };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn json_text<T: Serialize>(value: &T) -> Res<String> {
    Ok(serde_json::to_string_pretty(value)?)
}

fn run_lean(root: &Path, build: &Path, out: &Path, sources: &[&str]) -> Res<Vec<LeanCommand>> {
    let mut commands = Vec::new();
    for source in sources {
        let stem = Path::new(source)
            .file_stem()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let olean = build
            .join(format!("{stem}.olean"))
            .to_string_lossy()
            .into_owned();
        let cmd: Vec<String> = ["lean", "-o", &olean, source].map(String::from).to_vec();
        // The shell only merges stderr into stdout, as subprocess.STDOUT does.
        let check = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&cmd)
            .current_dir(root)
            .env("LEAN_PATH", build)
            .output()?;
        let text = String::from_utf8_lossy(&check.stdout).into_owned();
        let log = out.join(format!("{stem}.log"));
        fs::write(&log, &text)?;
        let returncode = check.status.code().unwrap_or(-1);
        commands.push(LeanCommand {
            command: cmd,
            returncode,
            log: log.strip_prefix(root)?.to_string_lossy().into_owned(),
        });
        if returncode != 0 || text.contains("sorryAx") {
            return Err(format!("Lean verification failed; see {}", log.display()).into());
        }
    }
    Ok(commands)
}

fn main() -> Res<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/uniform-inverse-branching");
    fs::create_dir_all(&out)?;
    let result = replay();
    fs::write(out.join("replay.json"), json_text(&result)? + "\n")?;
    let sources = [
        "CollatzAffine.lean",
        "lean/InverseFibreGrowth.lean",
        "lean/UniformInverseBranching.lean",
    ];
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let build: PathBuf = std::env::temp_dir().join(format!(
        "collatz-uniform-branch-{:x}{:x}",
        std::process::id(),
        nanos as u32
    ));
    fs::create_dir(&build)?;
    let commands = run_lean(root, &build, &out, &sources);
    let _ = fs::remove_dir_all(&build);
    let commands = commands?;
    let mut files: Vec<String> = sources.iter().map(|s| s.to_string()).collect();
    files.push("src/bin/verify-uniform-inverse-branching.rs".to_owned());
    files.push("results/uniform-inverse-branching/replay.json".to_owned());
    files.extend(commands.iter().map(|c| c.log.clone()));
    let mut sha256 = Vec::new();
    for f in files {
        let digest = Sha256::digest(fs::read(root.join(&f))?);
        sha256.push((
            f,
            digest
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>(),
        ));
    }
    let version = Command::new("lean").arg("--version").output()?;
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        lean_version: String::from_utf8_lossy(&version.stdout).trim().to_owned(),
        kernel_scope: [
            "Two distinct positive unit children at every root a not divisible by three",
            "Each child reaches a in six shortcut steps with exactly one odd step",
            "At depth h the leaf list has exactly 2^h distinct positive unit members",
            "Every leaf has endpoint a at time 6h, weight h, and 3^h*n <= 64^h*a",
        ],
        written_corollaries: [
            "If a < 3^h, every depth-h leaf lies below 2^(6h)",
            "For a hypothetical nonconvergent unit root, all leaves are nonconvergent",
            "No subexponential time-dependent bound for all fixed-root fibre sizes",
            "Uniform binary leaf distribution has h bits of conditional entropy given its endpoint",
        ],
        not_proved: [
            "Collatz convergence or divergence",
            "A lower bound on a single forward orbit from inverse-tree counts",
            "Any imported OpenAI math manuscript theorem or its applicability to Collatz",
        ],
        replay_summary: result.summary,
        commands,
        sha256: Digests(sha256),
    };
    fs::write(out.join("verification.json"), json_text(&manifest)? + "\n")?;
    println!("{}", json_text(&manifest.replay_summary)?);
    println!("All three fresh Lean builds passed; no sorryAx in printed dependencies.");
    Ok(())
}
