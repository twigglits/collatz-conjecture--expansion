//! Exact replay of the false fixed-budget axiom and its standalone Lean audit.
//! Run from the repository root (or a scratch copy of the relevant inputs).

use num_bigint::BigUint;
use serde::Serialize;
use serde::ser::SerializeMap;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const OUT: &str = "results/budget-axiom-audit";
const SOURCE: &str = "lean/BudgetAxiomAudit.lean";
const SELF: &str = "src/bin/verify-budget-axiom.rs";
const DOC: &str = "docs/BUDGET-AXIOM-AUDIT.md";
const REPLAY: &str = "results/budget-axiom-audit/replay.json";
const LOG: &str = "results/budget-axiom-audit/BudgetAxiomAudit.log";

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) { 3u32 * n + 1u32 } else { n >> 1u32 }
}

fn prefix_check(n: &BigUint) -> Vec<[u32; 3]> {
    assert!(*n >= BigUint::from(1u32) << 71u32 && n % 4u32 == BigUint::from(3u32));
    let mut x = n.clone();
    let mut odd = 0;
    let mut rows = Vec::new();
    for k in 0..=200u32 {
        assert_eq!(odd, k.div_ceil(2));
        assert!(!(k > 0 && k <= 200 && odd <= 44 && k - odd >= 71));
        rows.push([k, odd, k - odd]);
        odd += u32::from(x.bit(0));
        x = step(&x);
    }
    rows
}

#[derive(Serialize)]
struct FamilyCase {
    exponent: u32,
    q: u32,
    start: String,
}

#[derive(Serialize)]
struct Replay {
    witness: String,
    witness_above_2_pow_109: bool,
    prefixes_k_odd_even: Vec<[u32; 3]>,
    family: Vec<FamilyCase>,
    family_cases: usize,
    witness_first_arrival_at_one: u32,
    witness_peak_bits: u64,
    convergence_fuel: u32,
    fuel_exhausted: bool,
}

fn replay() -> Replay {
    let one = BigUint::from(1u32);
    let witness = (&one << 111u32) - &one;
    let prefixes = prefix_check(&witness);
    let mut family = Vec::new();
    for exponent in (101..133u32).chain([201, 512, 1024]) {
        for q in [1u32, 3, 5] {
            let n = (BigUint::from(q) << exponent) - &one;
            prefix_check(&n);
            family.push(FamilyCase {
                exponent,
                q,
                start: n.to_string(),
            });
        }
    }
    let (mut x, mut steps, mut peak) = (witness.clone(), 0, witness.clone());
    let fuel = 100_000;
    while x != one && steps < fuel {
        x = step(&x);
        steps += 1;
        if x > peak {
            peak.clone_from(&x);
        }
    }
    assert_eq!(
        x, one,
        "Fuel exhausted: witness convergence remains unresolved"
    );
    assert_eq!((steps, peak.bits()), (1476, 177));
    Replay {
        witness: witness.to_string(),
        witness_above_2_pow_109: witness >= &one << 109u32,
        prefixes_k_odd_even: prefixes,
        family_cases: family.len(),
        family,
        witness_first_arrival_at_one: steps,
        witness_peak_bits: peak.bits(),
        convergence_fuel: fuel,
        fuel_exhausted: false,
    }
}

struct BuildDir(PathBuf);

impl BuildDir {
    fn new() -> io::Result<Self> {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let base = std::env::temp_dir();
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        for attempt in 0..100 {
            let path = base.join(format!(
                "collatz-budget-axiom-{}-{stamp}-{attempt}",
                std::process::id()
            ));
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not allocate Lean build directory",
        ))
    }
}

impl Drop for BuildDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn python_text(bytes: Vec<u8>) -> Result<String, std::string::FromUtf8Error> {
    Ok(String::from_utf8(bytes)?
        .replace("\r\n", "\n")
        .replace('\r', "\n"))
}

fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = i64::try_from(t.as_secs()).unwrap();
    let rem = secs % 86_400;
    // Civil-from-days (Howard Hinnant), converting the Unix day to UTC Y-M-D.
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
    let fraction = if micros == 0 {
        String::new()
    } else {
        format!(".{micros:06}")
    };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 4],
    // Preserve the historical field name for the independent native checks.
    python_scope: [&'static str; 2],
    not_proved: [&'static str; 3],
    source_audited: &'static str,
    foreign_axiom_imported: bool,
    lean_version: String,
    command: [String; 4],
    returncode: i32,
    sha256: SourceHashes,
}

struct SourceHashes(Vec<(&'static str, String)>);

impl Serialize for SourceHashes {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (path, hash) in &self.0 {
            map.serialize_entry(path, hash)?;
        }
        map.end()
    }
}

fn write_json(
    path: impl AsRef<Path>,
    value: &impl Serialize,
) -> Result<(), Box<dyn std::error::Error>> {
    fs::write(path, serde_json::to_string_pretty(value)? + "\n")?;
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    fs::create_dir_all(OUT)?;
    let replay = replay();
    write_json(REPLAY, &replay)?;

    let (command, status, output) = {
        let build = BuildDir::new()?;
        let olean = build.0.join("BudgetAxiomAudit.olean");
        let command = [
            "lean".to_owned(),
            "-o".to_owned(),
            olean
                .into_os_string()
                .into_string()
                .map_err(|_| "non-UTF-8 Lean build path")?,
            SOURCE.to_owned(),
        ];
        // Merge both child streams into one pipe, preserving their order as
        // in subprocess.STDOUT, and drain it before waiting for the child.
        let (mut reader, writer) = io::pipe()?;
        let mut child = Command::new(&command[0])
            .args(&command[1..])
            .env("LEAN_PATH", &build.0)
            .stdout(writer.try_clone()?)
            .stderr(writer)
            .spawn()?;
        let mut bytes = Vec::new();
        reader.read_to_end(&mut bytes)?;
        (command, child.wait()?, python_text(bytes)?)
    };
    fs::write(LOG, &output)?;
    assert!(status.success(), "{output}");
    assert!(!output.contains("sorryAx") && !output.contains("ofReduceBool"));

    let verified_at_utc = utc_now();
    let version = Command::new("lean")
        .arg("--version")
        .stderr(std::process::Stdio::inherit())
        .output()?;
    assert!(version.status.success(), "lean --version failed");
    let lean_version = python_text(version.stdout)?.trim().to_owned();
    let sha256 = [SOURCE, SELF, DOC, REPLAY, LOG]
        .into_iter()
        .map(|path| fs::read(path).map(|bytes| (path, format!("{:x}", Sha256::digest(bytes)))))
        .collect::<io::Result<_>>()?;
    let record = Verification {
        verified_at_utc,
        conjecture_status: "unresolved",
        kernel_scope: [
            "witness hypotheses",
            "all 201 ordinary prefix counts",
            "negation of the stated universal budget",
            "arrival at one after 1476 steps",
        ],
        python_scope: [
            "105 finite family instances",
            "first arrival at one and peak for the witness",
        ],
        not_proved: [
            "Collatz for every positive integer",
            "foreign repository compilation",
            "full convergence for all 105 family instances",
        ],
        source_audited: "https://github.com/AIDoctrine/CollatzLayerA/blob/main/CollatzLayerA_v8_1_FINAL.lean",
        foreign_axiom_imported: false,
        lean_version,
        command,
        returncode: status.code().expect("successful Lean exit has a code"),
        sha256: SourceHashes(sha256),
    };
    write_json(Path::new(OUT).join("verification.json"), &record)?;
    let mut stdout = io::stdout().lock();
    write!(stdout, "{output}")?;
    writeln!(
        stdout,
        "Exact replay passed: {} family instances; witness reaches 1 in {} steps.",
        replay.family_cases, replay.witness_first_arrival_at_one
    )?;
    writeln!(
        stdout,
        "The fixed-budget axiom is false. Collatz remains unresolved."
    )?;
    Ok(())
}
