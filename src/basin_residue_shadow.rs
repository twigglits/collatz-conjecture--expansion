//! Shared by `verify-basin-residue-shadow` and `verify-residue-shadow-cost`: the two functions
//! that the Python script `verify_residue_shadow_cost.py` imported from
//! `verify_basin_residue_shadow.py`, and the helpers both programs need to run Lean and to write
//! their records. Exact integer arithmetic throughout.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{ser::SerializeMap, Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

pub const ROOT: &str = env!("CARGO_MANIFEST_DIR");
pub const SHARED_PATH: &str = "src/basin_residue_shadow.rs";

/// The parities of the first `k` steps of `n -> (3n+1)/2` or `n/2`, and the endpoint.
pub fn trace(n: &BigUint, k: u64) -> (Vec<u8>, BigUint) {
    let mut n = n.clone();
    let mut bits = Vec::new();
    for _ in 0..k {
        let odd = n.bit(0);
        bits.push(u8::from(odd));
        n = if odd { (n * 3u32 + 1u32) >> 1usize } else { n >> 1usize };
    }
    (bits, n)
}

/// `(e, period)` with `e < period = 2*3^(j-1)` and `a*2^e = y` modulo `3^j`.
pub fn power_lift(a: &BigUint, y: &BigUint, j: u64) -> (u64, u64) {
    let three = BigUint::from(3u32);
    assert!(j >= 1 && !(a % &three).is_zero() && !(y % &three).is_zero());
    let image = |e: u64, modulus: &BigUint| a * BigUint::from(2u32).modpow(&BigUint::from(e), modulus) % modulus;
    let mut modulus = three;
    let mut period = 2u64;
    let mut e = (0..2u64).find(|&e| image(e, &modulus) == y % &modulus).expect("a unit modulo three is a or 2a");
    for _ in 1..j {
        modulus *= 3u32;
        let target = y % &modulus;
        let candidates: Vec<u64> = (0..3u64)
            .map(|d| d.checked_mul(period).and_then(|s| s.checked_add(e)).expect("no overflow"))
            .filter(|&c| image(c, &modulus) == target)
            .collect();
        assert!(candidates.len() == 1);
        e = candidates[0];
        period = period.checked_mul(3).expect("no overflow");
    }
    assert!(e < period && BigUint::from(2u32).modpow(&BigUint::from(period), &modulus).is_one());
    assert!(image(e, &modulus) == y % &modulus);
    (e, period)
}

/// `a * 2^e`.
pub fn shifted(a: &BigUint, e: u64) -> BigUint {
    a << usize::try_from(e).expect("the exponent fits")
}

/// `2^a * 3^b` as a machine integer.
pub fn mixed_modulus(a: u32, b: u32) -> u64 {
    2u64.checked_pow(a).and_then(|x| x.checked_mul(3u64.checked_pow(b)?)).expect("no overflow")
}

/// Python's `int.bit_length`.
pub fn bit_length(n: u64) -> u64 {
    u64::from(u64::BITS - n.leading_zeros())
}

pub fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display())))
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

pub fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

/// The layout of Python's `json.dumps(value, indent=2)`.
pub fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

/// A map written in the order of insertion, as a Python dict is.
pub struct Ordered(pub Vec<(String, String)>);

impl Serialize for Ordered {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

#[derive(Serialize)]
pub struct Build {
    pub command: Vec<String>,
    pub returncode: i32,
    pub log: String,
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir(prefix: &str) -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("{prefix}{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// Fresh Lean builds of `sources`, in order, into a temporary directory that is removed at the
/// end; each log goes to `out_dir`. Standard error is merged into standard output. Stops at the
/// first build that fails or mentions `sorryAx`, after its log is written.
pub fn lean_builds(sources: &[&str], out_dir: &str, temp_prefix: &str) -> Vec<Build> {
    let directory = temp_dir(temp_prefix);
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let object = directory.0.join(format!("{stem}.olean"));
        let command: Vec<String> = ["lean".to_owned(), "-o".to_owned(), object.display().to_string(), (*source).to_owned()].to_vec();
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        let log = format!("{out_dir}/{stem}.log");
        fs::write(root(&log), &text).unwrap();
        let returncode = result.status.code().unwrap_or(-1);
        assert!(returncode == 0 && !text.contains("sorryAx"), "Lean verification failed: {}", root(&log).display());
        builds.push(Build { command, returncode, log });
    }
    builds
}

/// `lean --version`, run where the program was started, as the Python did.
pub fn lean_version() -> String {
    let out = Command::new("lean").arg("--version").output().unwrap();
    assert!(out.status.success(), "lean --version failed");
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
pub fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(t.as_secs()).unwrap(), t.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem / 60 % 60, rem % 60)
}

/// The digests of `files`, in that order, relative to the repository root.
pub fn digests(files: &[String]) -> Ordered {
    Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect())
}
