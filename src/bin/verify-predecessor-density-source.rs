//! Independently rebuild the pinned external predecessor-density proof.
//!
//! Usage: `verify-predecessor-density-source /tmp/.../assembled [--resume]`
//!
//! The assembled directory must come from the authenticated public supplement and baseline, and
//! its pinned Mathlib cache must already be available. All project modules are compiled
//! sequentially from source. Official third-party compiled dependencies are reused. This does not
//! prove density-one convergence or the Collatz conjecture.
//!
//! This program reproduces the output of `verify_predecessor_density_source.py`: the progress
//! lines on stdout, the build logs, `results/predecessor-density-review/progress.json` (rewritten
//! atomically before and after every module) and `verification.json`, with the same keys in the
//! same order. Only the digest of the script itself (here of this source file), timestamps,
//! elapsed times and the runner pid differ.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use collatz_search::python_float;
use sha2::{Digest, Sha256};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_SOURCE: &str = "src/bin/verify-predecessor-density-source.rs";
const OUT_RELATIVE: &str = "results/predecessor-density-review";
const EXPECTED_BASELINE: &str = "23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f";
const EXPECTED_TOOLCHAIN: &str = "leanprover/lean4:v4.30.0-rc2";
const PUBLIC: [&str; 3] = [
    "CollatzPredecessorDensity.predecessors_positive_lower_density",
    "CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample",
    "CollatzPredecessorDensity.universal_reaches_one_of_arbitrarily_dense_convergence",
];

// ---------------------------------------------------------------------------------------------
// An insertion-ordered JSON value, read and written as Python's `json` does (`indent=2`,
// `ensure_ascii`). Numbers keep their text, which Python's own `repr` produced when it wrote them.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum J {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    fn text(s: &str) -> J {
        J::Str(s.to_owned())
    }

    fn int(n: usize) -> J {
        J::Num(n.to_string())
    }

    fn find(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => panic!("not an object while looking up {key:?}"),
        }
    }

    /// `d[key]` (a missing key is a `KeyError`).
    fn get(&self, key: &str) -> &J {
        self.find(key).unwrap_or_else(|| panic!("KeyError: {key:?}"))
    }

    fn get_mut(&mut self, key: &str) -> &mut J {
        match self {
            J::Obj(entries) => entries
                .iter_mut()
                .find(|(k, _)| k == key)
                .map(|(_, v)| v)
                .unwrap_or_else(|| panic!("KeyError: {key:?}")),
            _ => panic!("not an object"),
        }
    }

    /// `d[key] = value`: an existing key keeps its position, a new key goes last.
    fn set(&mut self, key: &str, value: J) {
        let J::Obj(entries) = self else { panic!("not an object") };
        match entries.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 = value,
            None => entries.push((key.to_owned(), value)),
        }
    }

    /// `d.pop(key, None)`.
    fn pop(&mut self, key: &str) {
        let J::Obj(entries) = self else { panic!("not an object") };
        entries.retain(|(k, _)| k != key);
    }

    fn as_str(&self) -> &str {
        match self {
            J::Str(s) => s,
            other => panic!("not a string: {other:?}"),
        }
    }

    fn as_arr(&self) -> &Vec<J> {
        match self {
            J::Arr(items) => items,
            other => panic!("not a list: {other:?}"),
        }
    }

    fn as_arr_mut(&mut self) -> &mut Vec<J> {
        match self {
            J::Arr(items) => items,
            other => panic!("not a list: {other:?}"),
        }
    }

    /// Python's `==` on loaded JSON (dictionaries compare without regard to order).
    fn same(&self, other: &J) -> bool {
        match (self, other) {
            (J::Null, J::Null) => true,
            (J::Bool(a), J::Bool(b)) => a == b,
            (J::Num(a), J::Num(b)) => a == b || (a.parse::<f64>().is_ok() && a.parse::<f64>() == b.parse::<f64>()),
            (J::Str(a), J::Str(b)) => a == b,
            (J::Arr(a), J::Arr(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y)),
            (J::Obj(a), J::Obj(b)) => {
                a.len() == b.len()
                    && a.iter().all(|(k, v)| b.iter().any(|(k2, v2)| k == k2 && v.same(v2)))
            }
            _ => false,
        }
    }

    fn is_int(&self, value: u64) -> bool {
        matches!(self, J::Num(text) if text.parse::<u64>() == Ok(value))
    }
}

struct Parser<'a> {
    text: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    fn space(&mut self) {
        while matches!(self.text.get(self.at), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    fn expect(&mut self, literal: &str) {
        assert!(self.text[self.at..].starts_with(literal.as_bytes()), "invalid JSON at byte {}", self.at);
        self.at += literal.len();
    }

    fn value(&mut self) -> J {
        self.space();
        match self.text.get(self.at).copied().expect("invalid JSON: unexpected end") {
            b'{' => {
                self.at += 1;
                let mut object = J::Obj(Vec::new());
                self.space();
                if self.text.get(self.at) == Some(&b'}') {
                    self.at += 1;
                    return object;
                }
                loop {
                    self.space();
                    let key = self.string();
                    self.space();
                    self.expect(":");
                    let value = self.value();
                    object.set(&key, value);
                    self.space();
                    match self.text.get(self.at) {
                        Some(b',') => self.at += 1,
                        Some(b'}') => {
                            self.at += 1;
                            return object;
                        }
                        _ => panic!("invalid JSON object at byte {}", self.at),
                    }
                }
            }
            b'[' => {
                self.at += 1;
                let mut items = Vec::new();
                self.space();
                if self.text.get(self.at) == Some(&b']') {
                    self.at += 1;
                    return J::Arr(items);
                }
                loop {
                    items.push(self.value());
                    self.space();
                    match self.text.get(self.at) {
                        Some(b',') => self.at += 1,
                        Some(b']') => {
                            self.at += 1;
                            return J::Arr(items);
                        }
                        _ => panic!("invalid JSON list at byte {}", self.at),
                    }
                }
            }
            b'"' => J::Str(self.string()),
            b't' => {
                self.expect("true");
                J::Bool(true)
            }
            b'f' => {
                self.expect("false");
                J::Bool(false)
            }
            b'n' => {
                self.expect("null");
                J::Null
            }
            _ => {
                let start = self.at;
                while matches!(self.text.get(self.at), Some(b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E')) {
                    self.at += 1;
                }
                assert!(self.at > start, "invalid JSON at byte {start}");
                let number = std::str::from_utf8(&self.text[start..self.at]).expect("ASCII");
                assert!(number.parse::<f64>().is_ok(), "invalid JSON number {number:?}");
                J::Num(number.to_owned())
            }
        }
    }

    fn hex4(&mut self) -> u32 {
        let digits = std::str::from_utf8(self.text.get(self.at..self.at + 4).expect("invalid JSON escape"))
            .expect("invalid JSON escape");
        self.at += 4;
        u32::from_str_radix(digits, 16).expect("invalid JSON escape")
    }

    fn string(&mut self) -> String {
        assert_eq!(self.text.get(self.at), Some(&b'"'), "invalid JSON string at byte {}", self.at);
        self.at += 1;
        let mut bytes: Vec<u8> = Vec::new();
        loop {
            let byte = *self.text.get(self.at).expect("invalid JSON: unterminated string");
            self.at += 1;
            match byte {
                b'"' => return String::from_utf8(bytes).expect("JSON text is UTF-8"),
                b'\\' => {
                    let escape = *self.text.get(self.at).expect("invalid JSON escape");
                    self.at += 1;
                    let character = match escape {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let first = self.hex4();
                            let code = if (0xd800..0xdc00).contains(&first)
                                && self.text[self.at..].starts_with(b"\\u")
                            {
                                self.at += 2;
                                let second = self.hex4();
                                assert!((0xdc00..0xe000).contains(&second), "unpaired surrogate");
                                0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
                            } else {
                                first
                            };
                            char::from_u32(code).expect("unpaired surrogate")
                        }
                        _ => panic!("invalid JSON escape"),
                    };
                    let mut buffer = [0u8; 4];
                    bytes.extend_from_slice(character.encode_utf8(&mut buffer).as_bytes());
                }
                _ => bytes.push(byte),
            }
        }
    }
}

fn parse_json(text: &str) -> J {
    let mut parser = Parser { text: text.as_bytes(), at: 0 };
    let value = parser.value();
    parser.space();
    assert_eq!(parser.at, text.len(), "invalid JSON: extra data");
    value
}

fn dump_string(text: &str, out: &mut String) {
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' | '\u{7f}' => out.push(character),
            _ => {
                let mut units = [0u16; 2];
                for unit in character.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

fn dump(value: &J, depth: usize, out: &mut String) {
    match value {
        J::Null => out.push_str("null"),
        J::Bool(true) => out.push_str("true"),
        J::Bool(false) => out.push_str("false"),
        J::Num(text) => out.push_str(text),
        J::Str(text) => dump_string(text, out),
        J::Arr(items) if items.is_empty() => out.push_str("[]"),
        J::Obj(entries) if entries.is_empty() => out.push_str("{}"),
        J::Arr(items) => {
            out.push_str("[\n");
            for (index, item) in items.iter().enumerate() {
                out.push_str(&" ".repeat(2 * (depth + 1)));
                dump(item, depth + 1, out);
                out.push_str(if index + 1 < items.len() { ",\n" } else { "\n" });
            }
            out.push_str(&" ".repeat(2 * depth));
            out.push(']');
        }
        J::Obj(entries) => {
            out.push_str("{\n");
            for (index, (key, item)) in entries.iter().enumerate() {
                out.push_str(&" ".repeat(2 * (depth + 1)));
                dump_string(key, out);
                out.push_str(": ");
                dump(item, depth + 1, out);
                out.push_str(if index + 1 < entries.len() { ",\n" } else { "\n" });
            }
            out.push_str(&" ".repeat(2 * depth));
            out.push('}');
        }
    }
}

/// `json.dumps(value, indent=2) + '\n'`.
fn render(value: &J) -> String {
    let mut out = String::new();
    dump(value, 0, &mut out);
    out.push('\n');
    out
}

// ---------------------------------------------------------------------------------------------
// Helpers of the Python script
// ---------------------------------------------------------------------------------------------

/// Python's `str.isspace` (and so `\s` and `strip()`), which also counts U+001C to U+001F.
fn py_space(character: char) -> bool {
    character.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&character)
}

fn sha(path: &Path) -> String {
    let bytes = fs::read(path).unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    format!("{:x}", Sha256::digest(bytes))
}

fn read_text(path: &Path) -> String {
    let bytes = fs::read(path).unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    // `Path.read_text()`: UTF-8, with universal newlines.
    String::from_utf8(bytes).expect("file is UTF-8").replace("\r\n", "\n").replace('\r', "\n")
}

/// `subprocess.check_output(command, cwd=cwd, text=True).strip()`.
fn capture(command: &[&str], cwd: &Path) -> String {
    let output = Command::new(command[0])
        .args(&command[1..])
        .current_dir(cwd)
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .output()
        .unwrap_or_else(|error| panic!("cannot run {command:?}: {error}"));
    assert!(output.status.success(), "Command {command:?} returned non-zero exit status {:?}", output.status);
    let text = String::from_utf8(output.stdout).expect("command output is UTF-8");
    text.replace("\r\n", "\n").replace('\r', "\n").trim_matches(py_space).to_owned()
}

fn write_json(path: &Path, value: &J) {
    let mut name = path.file_name().expect("file name").to_os_string();
    name.push(".tmp");
    let temporary = path.with_file_name(name);
    fs::write(&temporary, render(value)).expect("write temporary file");
    fs::rename(&temporary, path).expect("replace file");
}

fn bad_log(text: &str) -> bool {
    ["sorryAx", "ofReduceBool", "declaration uses 'sorry'"].iter().any(|marker| text.contains(marker))
}

/// `re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)`.
fn find_axiom_blocks(audit: &str) -> Vec<(String, String)> {
    const LITERAL: &str = "' depends on axioms:";
    let mut blocks = Vec::new();
    let mut start = 0;
    while start < audit.len() {
        // `start` is always the position of a character; a match must begin with a quote.
        if audit.as_bytes()[start] == b'\'' {
            if let Some((end, declaration, body)) = match_block(audit, start, LITERAL) {
                blocks.push((declaration, body));
                start = end;
                continue;
            }
        }
        start += audit[start..].chars().next().expect("character").len_utf8();
    }
    blocks
}

fn match_block(audit: &str, start: usize, literal: &str) -> Option<(usize, String, String)> {
    let name_start = start + 1;
    // `[^']+` stops at the next quote and cannot give back anything that makes a quote follow.
    let name_end = name_start + audit[name_start..].find('\'')?;
    if name_end == name_start {
        return None;
    }
    let after_literal = audit[name_end..].strip_prefix(literal)?;
    let mut position = audit.len() - after_literal.len();
    position += after_literal.len() - after_literal.trim_start_matches(py_space).len();
    if audit.as_bytes().get(position) != Some(&b'[') {
        return None;
    }
    let body_start = position + 1;
    let body_end = body_start + audit[body_start..].find(']')?;
    Some((body_end + 1, audit[name_start..name_end].to_owned(), audit[body_start..body_end].to_owned()))
}

fn public_axiom_lines(audit: &str) -> Vec<String> {
    // Lean's pretty printer can wrap the list after any axiom name.
    let blocks = find_axiom_blocks(audit);
    assert!(blocks.len() == PUBLIC.len(), "{blocks:?}");
    let required: BTreeSet<String> =
        ["propext", "Classical.choice", "Quot.sound"].iter().map(|s| (*s).to_owned()).collect();
    let mut lines = Vec::new();
    for name in PUBLIC {
        let matches: Vec<&String> =
            blocks.iter().filter(|(declaration, _)| declaration == name).map(|(_, body)| body).collect();
        assert!(matches.len() == 1, "{name:?} {matches:?}");
        let actual: BTreeSet<String> =
            matches[0].split(',').map(|axiom| axiom.trim_matches(py_space).to_owned()).collect();
        assert!(actual == required, "{name:?} {actual:?}");
        let sorted: Vec<&str> = actual.iter().map(String::as_str).collect();
        lines.push(format!("'{name}' depends on axioms: [{}]", sorted.join(", ")));
    }
    lines
}

fn build_command(compiler: &Path, output: &Path, source_path: &str) -> Vec<String> {
    vec![
        compiler.to_string_lossy().into_owned(),
        "-DautoImplicit=false".to_owned(),
        "-DrelaxedAutoImplicit=false".to_owned(),
        "-Dpp.unicode.fun=true".to_owned(),
        "-o".to_owned(),
        output.to_string_lossy().into_owned(),
        source_path.to_owned(),
    ]
}

/// `build.rglob('*.olean')`: files and directories, links not followed.
fn rglob_olean(directory: &Path, found: &mut HashSet<PathBuf>) {
    let Ok(entries) = fs::read_dir(directory) else { return };
    for entry in entries {
        let entry = entry.expect("directory entry");
        let path = entry.path();
        if entry.file_name().to_string_lossy().ends_with(".olean") {
            found.insert(path.clone());
        }
        if entry.file_type().expect("file type").is_dir() {
            rglob_olean(&path, found);
        }
    }
}

type Modules = HashMap<String, J>;

#[allow(clippy::too_many_arguments)]
fn validate_resume(
    progress: &J,
    assembled: &Path,
    assembly_path: &Path,
    version: &str,
    dependencies: &J,
    ordered: &[String],
    modules: &Modules,
    build: &Path,
    compiler: &Path,
    logs: &Path,
) {
    assert!(progress.get("status").as_str() == "running", "Resume requires an interrupted running replay.");
    assert!(progress.get("assembled").as_str() == assembled.to_string_lossy());
    assert!(progress.get("assembly_sha256").as_str() == sha(assembly_path));
    assert!(progress.get("lean_version").as_str() == version);
    assert!(progress.get("external_dependencies").same(dependencies));
    assert!(progress.get("modules_total").is_int(u64::try_from(ordered.len()).expect("small")));
    let rows = progress.get("builds").as_arr();
    assert!(
        rows.len() <= ordered.len()
            && rows.iter().zip(ordered).all(|(row, module)| row.get("module").as_str() == module),
        "recorded modules differ from the order"
    );
    let mut expected_objects = HashSet::new();
    for row in rows {
        let module = row.get("module").as_str();
        let source = modules.get(module).unwrap_or_else(|| panic!("KeyError: {module:?}"));
        let output = build.join(format!("{}.olean", module.replace('.', "/")));
        let log = logs.join(format!("{module}.log"));
        assert!(
            row.get("returncode").is_int(0) && !bad_log(&read_text(&log)),
            "{module}"
        );
        assert!(row.get("source_sha256").as_str() == source.get("sha256").as_str(), "{module}");
        let command = J::Arr(
            build_command(compiler, &output, source.get("path").as_str()).iter().map(|s| J::text(s)).collect(),
        );
        assert!(row.get("command").same(&command), "{module}");
        assert!(row.get("log").as_str() == log_relative(module), "{module}");
        assert!(
            !is_symlink(&log) && matches!(row.get("log_sha256"), J::Str(digest) if *digest == sha(&log)),
            "{module}"
        );
        assert!(
            !is_symlink(&output) && matches!(row.get("olean_sha256"), J::Str(digest) if *digest == sha(&output)),
            "{module}"
        );
        expected_objects.insert(output);
    }
    let mut present = HashSet::new();
    rglob_olean(build, &mut present);
    assert!(present == expected_objects, "Unrecorded project objects present.");
}

fn is_symlink(path: &Path) -> bool {
    fs::symlink_metadata(path).map(|meta| meta.file_type().is_symlink()).unwrap_or(false)
}

fn log_relative(module: &str) -> String {
    format!("{OUT_RELATIVE}/build/{module}.log")
}

fn validate_sources(assembled: &Path, assembly: &J) -> Modules {
    assert!(assembly.get("baseline").get("sha256").as_str() == EXPECTED_BASELINE);
    assert!(read_text(&assembled.join("lean-toolchain")).trim_matches(py_space) == EXPECTED_TOOLCHAIN);
    let mut modules = Modules::new();
    for row in assembly.get("files").as_arr() {
        let relative = row.get("path").as_str();
        let path = assembled.join(relative);
        let is_file = fs::metadata(&path).map(|meta| meta.is_file()).unwrap_or(false);
        assert!(is_file && !is_symlink(&path), "{relative}");
        let size = fs::metadata(&path).expect("stat").len();
        assert!(row.get("bytes").is_int(size) && row.get("sha256").as_str() == sha(&path), "{relative}");
    }
    for row in assembly.get("files").as_arr() {
        if row.find("module").is_some() {
            modules.insert(row.get("module").as_str().to_owned(), row.clone());
        }
    }
    modules
}

struct Order<'a> {
    modules: &'a Modules,
    ordered: Vec<String>,
    active: HashSet<String>,
    seen: HashSet<String>,
}

impl Order<'_> {
    fn visit(&mut self, module: &str) {
        if self.seen.contains(module) {
            return;
        }
        assert!(!self.active.contains(module), "import cycle {module}");
        self.active.insert(module.to_owned());
        let row = self.modules.get(module).unwrap_or_else(|| panic!("KeyError: {module:?}"));
        for dep in row.get("imports").as_arr() {
            let dep = dep.as_str();
            if self.modules.contains_key(dep) {
                self.visit(dep);
            }
        }
        self.active.remove(module);
        self.seen.insert(module.to_owned());
        self.ordered.push(module.to_owned());
    }
}

fn order_modules(modules: &Modules) -> Vec<String> {
    let mut order = Order { modules, ordered: Vec::new(), active: HashSet::new(), seen: HashSet::new() };
    order.visit("CollatzPredecessorDensity");
    assert!(order.ordered.len() == 388);
    order.visit("Verification.ReleaseAudit");
    assert!(order.ordered.len() == modules.len() && modules.len() == 389);
    order.ordered
}

/// `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let elapsed = SystemTime::now().duration_since(UNIX_EPOCH).expect("clock after 1970");
    let seconds = i64::try_from(elapsed.as_secs()).expect("small");
    let micros = elapsed.subsec_micros();
    let (days, rest) = (seconds.div_euclid(86400), seconds.rem_euclid(86400));
    // Civil date from the day count (Howard Hinnant's algorithm).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let day_of_era = z.rem_euclid(146_097);
    let year_of_era = (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let mp = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = year_of_era + era * 400 + i64::from(month <= 2);
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rest / 3600,
        rest % 3600 / 60,
        rest % 60
    )
}

fn main() {
    let mut assembled_argument: Option<String> = None;
    let mut resume = false;
    for argument in std::env::args().skip(1) {
        if argument == "--resume" {
            resume = true;
        } else if !argument.starts_with('-') && assembled_argument.is_none() {
            assembled_argument = Some(argument);
        } else {
            eprintln!("usage: verify-predecessor-density-source assembled [--resume]");
            std::process::exit(2);
        }
    }
    let Some(assembled_argument) = assembled_argument else {
        eprintln!("usage: verify-predecessor-density-source assembled [--resume]");
        std::process::exit(2);
    };
    let root = Path::new(ROOT);
    let out = root.join(OUT_RELATIVE);
    let self_path = root.join(SELF_SOURCE);
    let assembled = fs::canonicalize(&assembled_argument).expect("assembled directory");
    let assembly_path = assembled.join("assembly.json");
    let assembly = parse_json(&read_text(&assembly_path));
    let modules = validate_sources(&assembled, &assembly);
    let ordered = order_modules(&modules);
    fs::create_dir_all(&out).expect("create results directory");
    // The operating system releases this lock even if the verifier is interrupted.
    let replay_lock = OpenOptions::new()
        .append(true)
        .create(true)
        .open(assembled.join(".source-replay.lock"))
        .expect("open lock file");
    replay_lock.try_lock().expect("another replay holds the lock");
    let logs = out.join("build");
    fs::create_dir_all(&logs).expect("create log directory");
    let version = capture(&["lean", "--version"], &assembled);
    assert!(
        version.contains("4.30.0-rc2") && version.contains("3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc"),
        "{version}"
    );
    let lock_path = assembled.join("lake-manifest.json");
    let lock_hash = sha(&lock_path);
    let lock = parse_json(&read_text(&lock_path));
    let mut dependency_rows = Vec::new();
    for package in lock.get("packages").as_arr() {
        let name = package.get("name").as_str();
        let checkout = assembled.join(".lake/packages").join(name);
        let revision = capture(&["git", "rev-parse", "HEAD"], &checkout);
        assert!(package.get("rev").as_str() == revision, "{name}");
        dependency_rows.push(J::Obj(vec![
            ("name".to_owned(), J::text(name)),
            ("revision".to_owned(), J::Str(revision)),
            ("compiled_dependencies_reused".to_owned(), J::Bool(true)),
        ]));
    }
    let dependencies = J::Arr(dependency_rows);
    let lean_path = capture(&["lake", "env", "printenv", "LEAN_PATH"], &assembled);
    let prefix = PathBuf::from(capture(&["lean", "--print-prefix"], &assembled));
    let compiler = prefix.join("bin/lean");
    let build = assembled.join(".lake/build/lib/lean");
    let started = utc_now();
    let progress_path = out.join("progress.json");
    let mut progress;
    if resume {
        let previous_progress_hash = sha(&progress_path);
        progress = parse_json(&read_text(&progress_path));
        validate_resume(
            &progress, &assembled, &assembly_path, &version, &dependencies, &ordered, &modules, &build,
            &compiler, &logs,
        );
        let validated = progress.get("builds").as_arr().len();
        if let Some(recorded) = progress.find("lake_manifest_sha256") {
            assert!(recorded.as_str() == lock_hash);
        }
        if progress.find("resume_sessions").is_none() {
            progress.set("resume_sessions", J::Arr(Vec::new()));
        }
        progress.get_mut("resume_sessions").as_arr_mut().push(J::Obj(vec![
            ("started_at_utc".to_owned(), J::text(&started)),
            ("validated_prior_modules".to_owned(), J::int(validated)),
            ("previous_progress_sha256".to_owned(), J::Str(previous_progress_hash)),
            ("verifier_sha256".to_owned(), J::Str(sha(&self_path))),
        ]));
    } else {
        // No imported author-supplied project objects may stand in for this replay.
        let mut present = HashSet::new();
        rglob_olean(&build, &mut present);
        assert!(present.is_empty(), "Choose a fresh assembled project or use --resume.");
        progress = J::Obj(vec![
            ("status".to_owned(), J::text("running")),
            ("started_at_utc".to_owned(), J::text(&started)),
            ("assembled".to_owned(), J::Str(assembled.to_string_lossy().into_owned())),
            ("assembly_sha256".to_owned(), J::Str(sha(&assembly_path))),
            ("lean_version".to_owned(), J::text(&version)),
            ("modules_total".to_owned(), J::int(ordered.len())),
            ("builds".to_owned(), J::Arr(Vec::new())),
            ("external_dependencies".to_owned(), dependencies.clone()),
            ("collatz_status".to_owned(), J::text("unresolved")),
        ]);
    }
    let previous_count = progress.get("builds").as_arr().len();
    progress.set("lake_manifest_sha256", J::text(&lock_hash));
    progress.set("runner_pid", J::Num(std::process::id().to_string()));
    progress.set("verifier_sha256", J::Str(sha(&self_path)));
    write_json(&progress_path, &progress);
    println!(
        "Serial replay: {previous_count} validated prior modules, {} remaining, {version}",
        ordered.len() - previous_count
    );
    let _ = std::io::stdout().flush();
    for (offset, module) in ordered[previous_count..].iter().enumerate() {
        let index = previous_count + 1 + offset;
        let row = &modules[module];
        let source = assembled.join(row.get("path").as_str());
        assert!(sha(&source) == row.get("sha256").as_str());
        let output = build.join(format!("{}.olean", module.replace('.', "/")));
        fs::create_dir_all(output.parent().expect("parent")).expect("create object directory");
        let log = logs.join(format!("{module}.log"));
        let command = build_command(&compiler, &output, row.get("path").as_str());
        progress.set("current_module", J::text(module));
        write_json(&progress_path, &progress);
        let before = Instant::now();
        let stream = File::create(&log).expect("open log");
        let status = Command::new(&command[0])
            .args(&command[1..])
            .current_dir(&assembled)
            .env("LEAN_PATH", &lean_path)
            .env("LEAN_NUM_THREADS", "1")
            .env("LEAN_STACK_SIZE_KB", "65536")
            .stdout(Stdio::from(stream.try_clone().expect("duplicate log handle")))
            .stderr(Stdio::from(stream))
            .status()
            .unwrap_or_else(|error| panic!("cannot run {}: {error}", command[0]));
        let elapsed = before.elapsed().as_secs_f64();
        let returncode: i64 = match status.code() {
            Some(code) => i64::from(code),
            None => -i64::from(status.signal().expect("signal")),
        };
        let log_text = read_text(&log);
        let bad = bad_log(&log_text);
        let olean = if output.exists() { J::Str(sha(&output)) } else { J::Null };
        let entry = J::Obj(vec![
            ("module".to_owned(), J::text(module)),
            ("source_sha256".to_owned(), J::text(row.get("sha256").as_str())),
            ("command".to_owned(), J::Arr(command.iter().map(|s| J::text(s)).collect())),
            ("returncode".to_owned(), J::Num(returncode.to_string())),
            ("elapsed_seconds".to_owned(), J::Num(python_float::repr(python_float::round(elapsed, 3)))),
            ("log".to_owned(), J::Str(log_relative(module))),
            ("log_sha256".to_owned(), J::Str(sha(&log))),
            ("olean_sha256".to_owned(), olean),
        ]);
        progress.get_mut("builds").as_arr_mut().push(entry);
        if returncode != 0 || bad {
            progress.set("status", J::text("failed"));
        }
        write_json(&progress_path, &progress);
        println!("[{index}/{}] {module}: exit {returncode}, {elapsed:.1}s", ordered.len());
        let _ = std::io::stdout().flush();
        assert!(returncode == 0 && !bad, "{log_text}");
    }
    validate_sources(&assembled, &assembly);
    assert!(sha(&lock_path) == lock_hash);
    let audit = read_text(&logs.join("Verification.ReleaseAudit.log"));
    let axiom_lines = public_axiom_lines(&audit);
    let rows = progress.get("builds").as_arr().len();
    progress.set("status", J::text("passed"));
    progress.set("finished_at_utc", J::Str(utc_now()));
    progress.set("axiom_lines", J::Arr(axiom_lines.iter().map(|line| J::text(line)).collect()));
    progress.set("fresh_project_modules", J::int(388));
    progress.set("fresh_audit_modules", J::int(1));
    progress.set("final_session_compiled_modules", J::int(rows - previous_count));
    progress.set("source_replay_includes_verified_prior_sessions", J::Bool(previous_count != 0));
    progress.set("full_third_party_source_rebuild", J::Bool(false));
    progress.set("independent_leanchecker_used", J::Bool(false));
    progress.set("density_one_convergence_proved", J::Bool(false));
    progress.pop("current_module");
    progress.pop("runner_pid");
    write_json(&progress_path, &progress);
    write_json(&out.join("verification.json"), &progress);
    println!("All project sources and public roots passed; the density-one premise remains unproved.");
    let _ = std::io::stdout().flush();
    drop(replay_lock);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_round_trip_keeps_order_and_layout() {
        let text = "{\n  \"b\": [],\n  \"a\": {},\n  \"c\": [\n    \"x\",\n    null,\n    5.493,\n    1e-05,\n    true\n  ],\n  \"d\": \"\\u00e9\\ud83d\\ude00\\n\"\n}\n";
        assert_eq!(render(&parse_json(text)), text);
    }

    #[test]
    fn axiom_blocks_follow_findall() {
        let audit = "'A.b' depends on axioms: [propext,\n  Classical.choice, Quot.sound]\nx 'bad' 'C' depends on axioms:[ ]\n'' depends on axioms: [q] 'D' depends on axioms: [";
        let blocks = find_axiom_blocks(audit);
        assert_eq!(
            blocks,
            vec![
                ("A.b".to_owned(), "propext,\n  Classical.choice, Quot.sound".to_owned()),
                ("C".to_owned(), " ".to_owned()),
            ]
        );
    }

    #[test]
    fn rounding_and_timestamp() {
        assert_eq!(python_float::repr(python_float::round(5.4930000001, 3)), "5.493");
        assert_eq!(format!("{:.1}", 0.25), "0.2");
        let now = utc_now();
        assert!(now.ends_with("+00:00") && now.len() >= 25);
    }
}
