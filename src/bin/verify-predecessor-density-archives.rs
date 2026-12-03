//! Authenticates the assembled external proof sources against both published ZIP files: checks the
//! size and SHA-256 of each archive, reads archive members without extracting them (a small private
//! ZIP reader with an RFC 1951 inflate and CRC-32 checks), compares the 404 assembled files byte for
//! byte with archive members, and writes `results/predecessor-density-review/archive-authentication.json`.
//! It does not compile Lean. Reproduces the output of the Python script `verify_predecessor_density_archives.py`.

use serde::Serialize;
use serde::ser::SerializeMap;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF: &str = "src/bin/verify-predecessor-density-archives.rs";
const OUT: &str = "results/predecessor-density-review/archive-authentication.json";

/// (kind, member prefix, size in bytes, SHA-256) of each archive.
const ARCHIVES: [(&str, &str, u64, &str); 2] = [
    ("baseline", "positive-density-log-time-collatz/", 914975,
     "23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f"),
    ("companion", "collatz-predecessor-density/", 55103,
     "55ceb4df0cca17ae728dc65b30bf5077000e1b47f2dc322454eea9f637ac75b3"),
];

fn digest(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

// ---------------------------------------------------------------- CRC-32

fn crc32(data: &[u8]) -> u32 {
    let mut table = [0u32; 256];
    for (i, slot) in table.iter_mut().enumerate() {
        let mut c = u32::try_from(i).expect("small");
        for _ in 0..8 {
            c = if c & 1 == 1 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
        }
        *slot = c;
    }
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc = table[usize::from(u8::try_from(crc & 0xFF).expect("byte") ^ b)] ^ (crc >> 8);
    }
    !crc
}

// ---------------------------------------------------------------- inflate (RFC 1951)

struct Bits<'a> {
    data: &'a [u8],
    pos: usize,
    buf: u32,
    cnt: u32,
}

impl Bits<'_> {
    fn take(&mut self, need: u32) -> Result<usize, String> {
        while self.cnt < need {
            let byte = *self.data.get(self.pos).ok_or("inflate: unexpected end of data")?;
            self.buf |= u32::from(byte) << self.cnt;
            self.pos += 1;
            self.cnt += 8;
        }
        let value = self.buf & ((1u32 << need) - 1);
        self.buf >>= need;
        self.cnt -= need;
        usize::try_from(value).map_err(|e| e.to_string())
    }
}

struct Huffman {
    count: [usize; 16],
    symbol: Vec<usize>,
}

impl Huffman {
    fn new(lengths: &[usize]) -> Result<Huffman, String> {
        let mut count = [0usize; 16];
        for &l in lengths {
            *count.get_mut(l).ok_or("inflate: bad code length")? += 1;
        }
        let mut left: i64 = 1;
        for &c in &count[1..] {
            left = left * 2 - i64::try_from(c).map_err(|e| e.to_string())?;
            if left < 0 {
                return Err("inflate: over-subscribed code".into());
            }
        }
        let mut offs = [0usize; 16];
        for l in 1..15 {
            offs[l + 1] = offs[l] + count[l];
        }
        let mut symbol = vec![0usize; lengths.len()];
        for (sym, &l) in lengths.iter().enumerate() {
            if l != 0 {
                *symbol.get_mut(offs[l]).ok_or("inflate: bad table")? = sym;
                offs[l] += 1;
            }
        }
        Ok(Huffman { count, symbol })
    }

    fn decode(&self, bits: &mut Bits) -> Result<usize, String> {
        let (mut code, mut first, mut index) = (0usize, 0usize, 0usize);
        for len in 1..16 {
            code |= bits.take(1)?;
            let count = self.count[len];
            if code < first + count {
                return self.symbol.get(index + (code - first)).copied().ok_or("inflate: bad symbol".into());
            }
            index += count;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err("inflate: invalid code".into())
    }
}

const LEN_BASE: [usize; 29] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59,
    67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA: [u32; 29] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4,
    5, 5, 5, 5, 0];
const DIST_BASE: [usize; 30] = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385,
    513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA: [u32; 30] = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10,
    10, 11, 11, 12, 12, 13, 13];

fn inflate_codes(bits: &mut Bits, out: &mut Vec<u8>, limit: usize, lit: &Huffman, dist: &Huffman)
    -> Result<(), String> {
    loop {
        let sym = lit.decode(bits)?;
        if sym < 256 {
            out.push(u8::try_from(sym).map_err(|e| e.to_string())?);
        } else if sym == 256 {
            return Ok(());
        } else {
            let i = sym - 257;
            let length = LEN_BASE.get(i).ok_or("inflate: bad length symbol")?
                + bits.take(LEN_EXTRA[i])?;
            let d = dist.decode(bits)?;
            let distance = DIST_BASE.get(d).ok_or("inflate: bad distance symbol")? + bits.take(DIST_EXTRA[d])?;
            if distance > out.len() {
                return Err("inflate: distance too far back".into());
            }
            for _ in 0..length {
                let byte = out[out.len() - distance];
                out.push(byte);
            }
        }
        if out.len() > limit {
            return Err("inflate: output longer than the recorded size".into());
        }
    }
}

fn inflate(data: &[u8], limit: usize) -> Result<Vec<u8>, String> {
    let mut bits = Bits { data, pos: 0, buf: 0, cnt: 0 };
    let mut out = Vec::new();
    loop {
        let last = bits.take(1)?;
        match bits.take(2)? {
            0 => {
                bits.buf = 0;
                bits.cnt = 0;
                let head = data.get(bits.pos..bits.pos + 4).ok_or("inflate: truncated stored block")?;
                let len = usize::from(u16::from_le_bytes([head[0], head[1]]));
                let nlen = usize::from(u16::from_le_bytes([head[2], head[3]]));
                if len != (!nlen & 0xFFFF) {
                    return Err("inflate: stored block length check failed".into());
                }
                bits.pos += 4;
                out.extend_from_slice(data.get(bits.pos..bits.pos + len).ok_or("inflate: truncated stored block")?);
                bits.pos += len;
            }
            1 => {
                let mut lengths = [8usize; 288];
                lengths[144..256].fill(9);
                lengths[256..280].fill(7);
                inflate_codes(&mut bits, &mut out, limit, &Huffman::new(&lengths)?, &Huffman::new(&[5usize; 30])?)?;
            }
            2 => {
                let nlen = bits.take(5)? + 257;
                let ndist = bits.take(5)? + 1;
                let ncode = bits.take(4)? + 4;
                if nlen > 286 || ndist > 30 {
                    return Err("inflate: too many codes".into());
                }
                const ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
                let mut cl = [0usize; 19];
                for &o in ORDER.iter().take(ncode) {
                    cl[o] = bits.take(3)?;
                }
                let clh = Huffman::new(&cl)?;
                let mut lengths = Vec::new();
                while lengths.len() < nlen + ndist {
                    let sym = clh.decode(&mut bits)?;
                    let (value, repeat) = match sym {
                        0..=15 => (sym, 1),
                        16 => (*lengths.last().ok_or("inflate: repeat without previous length")?, 3 + bits.take(2)?),
                        17 => (0, 3 + bits.take(3)?),
                        _ => (0, 11 + bits.take(7)?),
                    };
                    lengths.extend(std::iter::repeat_n(value, repeat));
                }
                if lengths.len() != nlen + ndist {
                    return Err("inflate: code lengths overrun".into());
                }
                inflate_codes(&mut bits, &mut out, limit,
                    &Huffman::new(&lengths[..nlen])?, &Huffman::new(&lengths[nlen..])?)?;
            }
            _ => return Err("inflate: invalid block type".into()),
        }
        if out.len() > limit {
            return Err("inflate: output longer than the recorded size".into());
        }
        if last == 1 {
            return Ok(out);
        }
    }
}

// ---------------------------------------------------------------- ZIP reading

struct Entry {
    name: String,
    flags: u16,
    method: u16,
    crc: u32,
    csize: usize,
    size: usize,
    local: usize,
}

fn le16(data: &[u8], at: usize) -> Result<u16, String> {
    let b = data.get(at..at + 2).ok_or("zip: truncated")?;
    Ok(u16::from_le_bytes([b[0], b[1]]))
}

fn le32(data: &[u8], at: usize) -> Result<u32, String> {
    let b = data.get(at..at + 4).ok_or("zip: truncated")?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn to_usize(v: u32) -> usize {
    usize::try_from(v).expect("usize holds a u32")
}

/// Central directory entries in directory order (as Python's `namelist()`).
fn zip_entries(data: &[u8]) -> Result<Vec<Entry>, String> {
    let low = data.len().saturating_sub(22 + 65535);
    let eocd = (low..=data.len().checked_sub(22).ok_or("zip: too short")?)
        .rev()
        .find(|&i| data[i..i + 4] == [0x50, 0x4b, 0x05, 0x06])
        .ok_or("zip: no end of central directory")?;
    let total = usize::from(le16(data, eocd + 10)?);
    let cd_size = to_usize(le32(data, eocd + 12)?);
    let cd_offset = to_usize(le32(data, eocd + 16)?);
    if total == 0xFFFF || cd_size == 0xFFFF_FFFF || cd_offset == 0xFFFF_FFFF {
        return Err("zip: zip64 not supported".into());
    }
    if cd_offset + cd_size != eocd {
        return Err("zip: central directory does not end at the end record".into());
    }
    let mut entries = Vec::new();
    let mut at = cd_offset;
    for _ in 0..total {
        if le32(data, at)? != 0x0201_4b50 {
            return Err("zip: bad central directory entry".into());
        }
        let flags = le16(data, at + 8)?;
        let (nlen, elen, clen) = (usize::from(le16(data, at + 28)?), usize::from(le16(data, at + 30)?),
            usize::from(le16(data, at + 32)?));
        let raw = data.get(at + 46..at + 46 + nlen).ok_or("zip: truncated name")?;
        let name = if flags & 0x800 != 0 {
            String::from_utf8(raw.to_vec()).map_err(|e| e.to_string())?
        } else if raw.is_ascii() {
            String::from_utf8(raw.to_vec()).map_err(|e| e.to_string())?
        } else {
            return Err("zip: non-ASCII name without the UTF-8 flag".into());
        };
        entries.push(Entry {
            name, flags, method: le16(data, at + 10)?, crc: le32(data, at + 16)?,
            csize: to_usize(le32(data, at + 20)?), size: to_usize(le32(data, at + 24)?),
            local: to_usize(le32(data, at + 42)?),
        });
        at += 46 + nlen + elen + clen;
    }
    if at != eocd {
        return Err("zip: central directory size mismatch".into());
    }
    Ok(entries)
}

/// The member's bytes, with the CRC-32 and size checked.
fn zip_read(data: &[u8], e: &Entry) -> Result<Vec<u8>, String> {
    if e.flags & 1 != 0 {
        return Err("zip: encrypted member".into());
    }
    if le32(data, e.local)? != 0x0403_4b50 {
        return Err("zip: bad local header".into());
    }
    let (nlen, elen) = (usize::from(le16(data, e.local + 26)?), usize::from(le16(data, e.local + 28)?));
    if data.get(e.local + 30..e.local + 30 + nlen) != Some(e.name.as_bytes()) {
        return Err(format!("zip: local name differs for {}", e.name));
    }
    let start = e.local + 30 + nlen + elen;
    let packed = data.get(start..start + e.csize).ok_or("zip: truncated member")?;
    let bytes = match e.method {
        0 => packed.to_vec(),
        8 => inflate(packed, e.size)?,
        m => return Err(format!("zip: unsupported method {m}")),
    };
    if bytes.len() != e.size || crc32(&bytes) != e.crc {
        return Err(format!("zip: bad CRC-32 or size for {}", e.name));
    }
    Ok(bytes)
}

// ---------------------------------------------------------------- record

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
struct Identity {
    path: String,
    bytes: u64,
    sha256: String,
}

#[derive(Serialize)]
struct Archives {
    baseline: Identity,
    companion: Identity,
}

#[derive(Serialize)]
struct Row {
    path: String,
    archive: String,
    member: String,
    sha256: String,
    bytes: u64,
}

/// Counter: keys in order of first use.
struct Counts(Vec<(String, u64)>);

impl Serialize for Counts {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut map = s.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    checked_at_utc: String,
    assembled: String,
    assembly_sha256: String,
    archives: Archives,
    counts: Counts,
    files: Vec<Row>,
    verifier_sha256: String,
    lean_replay_performed_by_this_script: bool,
    collatz_status: &'static str,
}

/// `json.dumps(..., indent=2)` escapes every non-ASCII character as \uXXXX.
fn ascii_json(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        if c.is_ascii() {
            out.push(c);
        } else {
            let mut units = [0u16; 2];
            for u in c.encode_utf16(&mut units) {
                out.push_str(&format!("\\u{u:04x}"));
            }
        }
    }
    out
}

fn resolve(p: &Path) -> String {
    fs::canonicalize(p).expect("resolvable path").to_str().expect("UTF-8 path").to_string()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 3 {
        eprintln!("usage: verify-predecessor-density-archives assembled baseline_zip companion_zip");
        std::process::exit(2);
    }
    let zips = [PathBuf::from(&args[1]), PathBuf::from(&args[2])];
    let mut archive_data: HashMap<&str, HashMap<String, Vec<u8>>> = HashMap::new();
    let mut identities = Vec::new();
    for (&(kind, prefix, size, expected), path) in ARCHIVES.iter().zip(&zips) {
        let raw = fs::read(path).expect("archive readable");
        assert!(u64::try_from(raw.len()).expect("size") == size && digest(&raw) == expected, "{kind}");
        let entries = zip_entries(&raw).expect("readable archive");
        let names: HashSet<&str> = entries.iter().map(|e| e.name.as_str()).collect();
        assert!(names.len() == entries.len(), "Duplicate archive members");
        let mut members = HashMap::new();
        for e in &entries {
            if let Some(member) = e.name.strip_prefix(prefix) {
                if !e.name.ends_with('/') {
                    members.insert(member.to_string(), zip_read(&raw, e).expect("readable member"));
                }
            }
        }
        archive_data.insert(kind, members);
        identities.push(Identity { path: resolve(path), bytes: size, sha256: expected.to_string() });
    }
    let assembled_path = PathBuf::from(&args[0]);
    let assembled_str = resolve(&assembled_path);
    let assembled = PathBuf::from(&assembled_str);
    let assembly_bytes = fs::read(assembled.join("assembly.json")).expect("assembly.json readable");
    let assembly: Value = serde_json::from_slice(&assembly_bytes).expect("assembly.json is JSON");
    let (baseline, companion) = (&archive_data["baseline"], &archive_data["companion"]);
    let text = |m: &HashMap<String, Vec<u8>>, name: &str| -> Value {
        serde_json::from_slice(m.get(name).expect("member present")).expect("member is JSON")
    };
    assert!(assembly["baseline"] == text(companion, "baseline.json"));
    let member_digest = |m: &HashMap<String, Vec<u8>>, name: &str| digest(m.get(name).expect("member present"));
    assert!(assembly["baseline_source_manifest_sha256"].as_str() == Some(&member_digest(baseline, "source-manifest.json")));
    assert!(assembly["baseline_project_build_receipt_sha256"].as_str()
        == Some(&member_digest(baseline, "evidence/project-build.json")));
    assert!(assembly["thin_manifest_sha256"].as_str() == Some(&member_digest(companion, "source-manifest.json")));
    let thin = text(companion, "source-manifest.json");
    assert!(assembly["public_roots"] == thin["public_roots"]);
    let files = assembly["files"].as_array().expect("files list");
    let distinct: HashSet<&str> = files.iter().map(|r| r["path"].as_str().expect("path")).collect();
    assert!(files.len() == distinct.len() && distinct.len() == 404);
    let modules: HashSet<&str> = files.iter().filter_map(|r| r.get("module")).map(|m| m.as_str().expect("module")).collect();
    assert!(modules.len() == 389);
    let mut rows = Vec::new();
    let mut counts: Vec<(String, u64)> = Vec::new();
    for row in files {
        let path = row["path"].as_str().expect("path");
        let (kind, member) = if let Some(rest) = path.strip_prefix("BASELINE_") {
            ("baseline", rest)
        } else if companion.contains_key(path) {
            ("companion", path)
        } else {
            ("baseline", path)
        };
        let expected = archive_data[kind].get(member).expect("archive member present");
        let local = assembled.join(path);
        let is_link = fs::symlink_metadata(&local).map(|m| m.file_type().is_symlink()).unwrap_or(false);
        assert!(!is_link && fs::read(&local).expect("assembled file readable") == *expected, "{path}");
        let sha = digest(expected);
        let bytes = u64::try_from(expected.len()).expect("size");
        assert!(row["sha256"].as_str() == Some(&sha) && row["bytes"].as_u64() == Some(bytes), "{path}");
        if let Some(module) = row.get("module") {
            let module = module.as_str().expect("module");
            assert!(path == format!("{}.lean", module.replace('.', "/")), "{path}");
            let key = format!("{kind}_lean_modules");
            match counts.iter_mut().find(|(k, _)| *k == key) {
                Some(slot) => slot.1 += 1,
                None => counts.push((key, 1)),
            }
        }
        rows.push(Row { path: path.to_string(), archive: kind.to_string(), member: member.to_string(),
            sha256: sha, bytes });
    }
    let total: u64 = counts.iter().map(|(_, n)| n).sum();
    assert!(assembly["local_lean_source_files"].as_u64() == Some(total) && total == 389);
    let mut sorted = counts.clone();
    sorted.sort();
    assert!(sorted == [("baseline_lean_modules".to_string(), 377), ("companion_lean_modules".to_string(), 12)]);
    let mut ids = identities.into_iter();
    let record = Record {
        status: "passed_archive_and_assembled_source_identity",
        checked_at_utc: utc_now(),
        assembled: assembled_str.clone(),
        assembly_sha256: digest(&assembly_bytes),
        archives: Archives { baseline: ids.next().expect("two"), companion: ids.next().expect("two") },
        counts: Counts(counts),
        files: rows,
        verifier_sha256: digest(&fs::read(Path::new(ROOT).join(SELF)).expect("own source readable")),
        lean_replay_performed_by_this_script: false,
        collatz_status: "unresolved",
    };
    let output = Path::new(ROOT).join(OUT);
    fs::create_dir_all(output.parent().expect("parent")).expect("create results directory");
    let body = ascii_json(&serde_json::to_string_pretty(&record).expect("serialises"));
    fs::write(&output, body + "\n").expect("write record");
    println!("Authenticated {} assembled files, including 389 Lean modules; no theorem replayed.", record.files.len());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crc_of_check_string() {
        assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
    }

    #[test]
    fn inflate_stored_and_fixed() {
        assert_eq!(inflate(&[1, 3, 0, 0xFC, 0xFF, b'a', b'b', b'c'], 3).unwrap(), b"abc");
        assert_eq!(inflate(&[0xCB, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00], 5).unwrap(), b"hello");
        assert!(inflate(&[0xCB, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00], 4).is_err());
    }
}
