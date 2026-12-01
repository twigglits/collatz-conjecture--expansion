//! Enumerates every inverse branch at the listed depths and replays transport, and tests the
//! written unit-root obstruction to bounded two-sided meetings, then rebuilds the Lean files
//! that prove the universal inverse-level transport. Replaced a Python script with the same output.

use num_bigint::BigUint;
use serde::Serialize;
use serde::ser::SerializeMap;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/adaptive-inverse-barrier";
const SELF: &str = "src/bin/verify-adaptive-inverse-barrier.rs";

type Level = HashMap<BigUint, u32>;

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn u(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1u32 } else { n >> 1u32 }
}

fn previous(level: &Level) -> Level {
    let mut result = Level::new();
    for (n, &j) in level {
        result.insert(n << 1u32, j);
        if n % 3u32 == big(2) {
            let child = ((n << 1u32) - 1u32) / 3u32;
            assert!(child > BigUint::from(0u32) && child.bit(0) && u(&child) == *n);
            if let Some(&old) = result.get(&child) {
                assert_eq!(old, j + 1);
            }
            result.insert(child, j + 1);
        }
    }
    result
}

#[derive(Serialize)]
struct InverseRecord {
    #[serde(rename = "K")]
    k: u32,
    quotient: String,
    depth: u32,
    ancestors: usize,
}

#[derive(Serialize)]
struct Witness {
    #[serde(rename = "K")]
    k: u32,
    start: String,
    complete_inverse_nodes: usize,
}

#[derive(Serialize)]
struct Summary {
    all_checks_passed: bool,
    inverse_depth_range: [u32; 2],
    inverse_root_checks: u32,
    transported_ancestor_checks: usize,
    meeting_depth_range: [u32; 2],
    two_sided_roots: usize,
    complete_meeting_nodes: usize,
}

#[derive(Serialize)]
struct Replay {
    #[serde(flatten)]
    summary: Summary,
    inverse_records: Vec<InverseRecord>,
    two_sided_witnesses: Vec<Witness>,
}

fn replay() -> Replay {
    let mut inverse_checks = 0;
    let mut records = Vec::new();
    for k_big in 1..=20u32 {
        for q in [big(1), big(2), big(17), (BigUint::from(1u32) << 128u32) + 2u32] {
            let a = BigUint::from(3u32).pow(k_big) * &q + 1u32;
            let mut level = Level::from([(a.clone(), 0)]);
            let mut base = Level::from([(big(1), 0)]);
            for k in 0..=k_big {
                let expected: Level = base
                    .iter()
                    .map(|(r, &j)| {
                        let shift = (BigUint::from(2u32).pow(k) * BigUint::from(3u32).pow(k_big - j)) * &q;
                        (r + shift, j)
                    })
                    .collect();
                assert_eq!(expected.len(), base.len());
                assert_eq!(expected, level);
                assert!(level.keys().all(|m| *m >= a));
                if k > 0 {
                    assert!(level.keys().all(|m| *m > a));
                }
                inverse_checks += level.len();
                records.push(InverseRecord {
                    k: k_big,
                    quotient: q.to_string(),
                    depth: k,
                    ancestors: level.len(),
                });
                if k < k_big {
                    base = previous(&base);
                    level = previous(&level);
                }
            }
        }
    }
    let mut meetings = 0;
    let mut witnesses = Vec::new();
    for k_big in 1..=18u32 {
        let p = BigUint::from(2u32).pow(k_big);
        let q = BigUint::from(3u32).pow(k_big);
        // 3^K is odd, so its inverse modulo 2^K is 3^(2^(K-1)-1).
        let inverse = q.modpow(&((BigUint::from(1u32) << (k_big - 1)) - 1u32), &p);
        assert_eq!((&q * &inverse) % &p, BigUint::from(1u32) % &p);
        let neg = (&p - (&inverse * 2u32) % &p) % &p;
        let mut n0 = &q * neg + 1u32;
        if n0 <= BigUint::from(1u32) {
            n0 += &p * &q;
        }
        for t in [big(0), big(1), big(3), big(1) << 64u32] {
            let n = &n0 + &p * &q * t;
            assert!(n > BigUint::from(1u32) && &n % &q == BigUint::from(1u32) && (&n + 1u32) % &p == BigUint::from(0u32));
            let mut x = n.clone();
            let mut count = 0;
            for a in 0..=k_big {
                assert_eq!(
                    BigUint::from(2u32).pow(a) * (&x + 1u32),
                    BigUint::from(3u32).pow(a) * (&n + 1u32)
                );
                let mut level = Level::from([(x.clone(), 0)]);
                for b in 0..=k_big {
                    assert!(level.keys().all(|m| *m >= n), "{k_big} {n} {a} {b}");
                    count += level.len();
                    if b < k_big {
                        level = previous(&level);
                    }
                }
                x = u(&x);
            }
            meetings += count;
            witnesses.push(Witness { k: k_big, start: n.to_string(), complete_inverse_nodes: count });
        }
    }
    Replay {
        summary: Summary {
            all_checks_passed: true,
            inverse_depth_range: [1, 20],
            inverse_root_checks: 80,
            transported_ancestor_checks: inverse_checks,
            meeting_depth_range: [1, 18],
            two_sided_roots: witnesses.len(),
            complete_meeting_nodes: meetings,
        },
        inverse_records: records,
        two_sided_witnesses: witnesses,
    }
}

struct BuildDir(PathBuf);

impl BuildDir {
    fn new() -> io::Result<Self> {
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        for attempt in 0..100 {
            let path = std::env::temp_dir().join(format!(
                "collatz-adaptive-inverse-{}-{stamp}-{attempt}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists, "no build directory"))
    }
}

impl Drop for BuildDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn python_text(bytes: Vec<u8>) -> Result<String, std::string::FromUtf8Error> {
    Ok(String::from_utf8(bytes)?.replace("\r\n", "\n").replace('\r', "\n"))
}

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
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Command_ {
    command: Vec<String>,
    returncode: i32,
    log: String,
}

struct Hashes(Vec<(String, String)>);

impl Serialize for Hashes {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (path, hash) in &self.0 {
            map.serialize_entry(path, hash)?;
        }
        map.end()
    }
}

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_version: String,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 3],
    not_proved: [&'static str; 4],
    replay_summary: Summary,
    commands: Vec<Command_>,
    sha256: Hashes,
}

fn write_json(path: &Path, value: &impl Serialize) -> Result<(), Box<dyn std::error::Error>> {
    fs::write(path, serde_json::to_string_pretty(value)? + "\n")?;
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let root = Path::new(ROOT);
    let out = root.join(OUT);
    fs::create_dir_all(&out)?;
    let data = replay();
    write_json(&out.join("replay.json"), &data)?;
    let sources = [
        "CollatzAffine.lean",
        "CollatzPacking.lean",
        "lean/InverseFibreGrowth.lean",
        "lean/BasinResidueShadow.lean",
        "lean/AdaptiveInverseBarrier.lean",
    ];
    let mut commands = Vec::new();
    {
        let build = BuildDir::new()?;
        for source in sources {
            let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
            let olean = build.0.join(format!("{stem}.olean"));
            let cmd = vec![
                "lean".to_owned(),
                "-o".to_owned(),
                olean.into_os_string().into_string().map_err(|_| "non-UTF-8 path")?,
                source.to_owned(),
            ];
            let (mut reader, writer) = io::pipe()?;
            let mut child = Command::new(&cmd[0])
                .args(&cmd[1..])
                .current_dir(root)
                .env("LEAN_PATH", &build.0)
                .stdout(writer.try_clone()?)
                .stderr(writer)
                .spawn()?;
            let mut bytes = Vec::new();
            reader.read_to_end(&mut bytes)?;
            let status = child.wait()?;
            let text = python_text(bytes)?;
            let log = format!("{OUT}/{stem}.log");
            fs::write(root.join(&log), &text)?;
            let returncode = status.code().unwrap_or(-1);
            commands.push(Command_ { command: cmd, returncode, log: log.clone() });
            if returncode != 0 || text.contains("sorryAx") {
                return Err(format!("Lean verification failed: {log}").into());
            }
        }
    }
    let mut files: Vec<String> = sources.iter().map(|s| s.to_string()).collect();
    files.push(SELF.to_owned());
    files.push(format!("{OUT}/replay.json"));
    files.extend(commands.iter().map(|c| c.log.clone()));
    let verified_at_utc = utc_now();
    let version = Command::new("lean").arg("--version").stderr(std::process::Stdio::inherit()).output()?;
    assert!(version.status.success(), "lean --version failed");
    let lean_version = python_text(version.stdout)?.trim().to_owned();
    let sha256 = files
        .into_iter()
        .map(|f| fs::read(root.join(&f)).map(|b| (f, format!("{:x}", Sha256::digest(b)))))
        .collect::<io::Result<_>>()?;
    let manifest = Manifest {
        verified_at_utc,
        conjecture_status: "unresolved",
        lean_version,
        kernel_scope: [
            "All depth-k ancestors of 3^K*q+1, k<=K, are affine lifts of depth-k ancestors of one",
            "The converse lift is valid at every such depth",
            "No positive ancestor within K steps is smaller than 3^K*q+1",
        ],
        written_scope: [
            "For q>0 every positive-depth ancestor in this range is strictly larger",
            "If n=1 modulo 3^K and n=-1 modulo 2^K, no smaller-start meeting has both times at most K",
            "These unit-root witnesses are unbounded and admit logarithmic lower bounds on meeting time",
        ],
        not_proved: [
            "Full Collatz conjecture",
            "An obstruction to all unbounded adaptive path rules",
            "Kernel proof of the unit-root two-sided meeting obstruction",
            "Any uniform upper bound on a successful meeting horizon",
        ],
        replay_summary: data.summary,
        commands,
        sha256: Hashes(sha256),
    };
    write_json(&out.join("verification.json"), &manifest)?;
    println!("{}", serde_json::to_string_pretty(&manifest.replay_summary)?);
    println!("Five fresh Lean builds passed; two-sided unit-root extension is written.");
    Ok(())
}
