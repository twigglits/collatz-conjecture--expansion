//! Checking one particular Lean file.
//!
//! `kernel_check` is used by verifiers whose note has a kernel proof. It is
//! NOT a defence against an arbitrary hostile Lean file: Lean lets a file
//! change notation, instances, printing and commands, and no check of the
//! compiler's output can be complete. It accepts exactly one file, the one
//! whose SHA-256 digest the calling verifier has on record, and for that
//! file it confirms that
//! - `lean` is the version named in `lean-toolchain`;
//! - the file passes the static checks of `source_problem`: outside
//!   comments it contains none of the words and characters listed below
//!   (they could hide an unproved step, change the meaning of a statement
//!   or of a command, or forge output), every `instance` is a `Decidable`
//!   instance, the code is one namespace block, and after the namespace
//!   there are only `#print axioms` lines for the root theorems;
//! - a temporary copy of the file body followed by this program's own
//!   commands compiles, and Lean prints nothing but the answers to those
//!   commands; the commands are, for every root theorem, `#check`, `#check`
//!   with `pp.all` (which shows every instance and implicit argument and
//!   uses no notation) and `#print axioms`, followed by the extra commands
//!   of the caller (kernel evaluations, which print nothing);
//! - every statement is the recorded one, the digest of every `pp.all`
//!   statement is the recorded one, and the axioms are among
//!   `ALLOWED_AXIOMS`.
//!
//! The meaning of the statements rests on the definitions in the Lean file;
//! they are short and are meant to be read. A changed file is rejected
//! until it has been read again and its digest, statements and statement
//! digests have been updated in the calling verifier; `constants` prints
//! them for the file as it is.

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::Path;

/// The only axioms a root theorem may depend on.
pub const ALLOWED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

/// Words that must not occur in the Lean file outside comments.
pub const FORBIDDEN_WORDS: [&str; 44] = [
    "sorry", "admit", "native_decide", "axiom", "unsafe", "partial", "opaque", "implemented_by", "extern",
    "set_option", "import", "notation", "macro", "macro_rules", "syntax", "elab", "elab_rules", "run_cmd",
    "attribute", "local", "scoped", "open", "export", "universe", "mutual", "class", "inductive", "infix",
    "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat", "initialize", "builtin_initialize",
    "deriving", "_root_", "type_of", "csimp", "reducible", "irreducible", "private", "protected", "noncomputable",
];

/// Pieces of text that must not occur in the Lean file outside comments: string and quoted-name
/// delimiters (comment markers can hide in them), every `#` command, and attribute brackets.
pub const FORBIDDEN_TEXT: [&str; 5] = ["\"", "«", "»", "#", "@["];

/// A root theorem: its name inside the namespace, the statement that `#check` must print (white
/// space normalised) and the SHA-256 digest of the statement that `#check` prints with `pp.all`.
pub struct Root<'a> {
    pub name: &'a str,
    pub statement: &'a str,
    pub explicit_sha256: &'a str,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// The Lean source without comments (block comments nest; `--` runs to the end of the line).
/// This agrees with Lean's own reading as long as the code has no string or quoted name, which
/// `source_problem` rejects.
pub fn strip_lean_comments(src: &str) -> Result<String, String> {
    let b = src.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let (mut i, mut depth) = (0usize, 0usize);
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else if depth > 0 {
            if b[i] == b'\n' {
                out.push(b'\n');
            }
            i += 1;
        } else if i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    if depth != 0 {
        return Err("unterminated comment".to_string());
    }
    String::from_utf8(out).map_err(|_| "the source is not UTF-8 after removing comments".to_string())
}

/// `word` occurs in `text` as a whole token.
pub fn has_token(text: &str, word: &str) -> bool {
    token_positions(text, word).next().is_some()
}

fn token_positions<'a>(text: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut from = 0;
    std::iter::from_fn(move || {
        while let Some(pos) = text[from..].find(word) {
            let start = from + pos;
            let end = start + word.len();
            from = end;
            let before = text[..start].chars().next_back();
            let after = text[end..].chars().next();
            if !before.is_some_and(ident) && !after.is_some_and(ident) {
                return Some(start);
            }
        }
        None
    })
}

/// The first reason to reject the body of a Lean file (everything up to and including the last
/// `end <namespace>`), or `None`.
pub fn source_problem(body: &str, namespace: &str) -> Option<String> {
    let code = match strip_lean_comments(body) {
        Ok(code) => code,
        Err(e) => return Some(e),
    };
    for text in FORBIDDEN_TEXT {
        if code.contains(text) {
            return Some(format!("the code contains `{text}`"));
        }
    }
    for word in FORBIDDEN_WORDS {
        if has_token(&code, word) {
            return Some(format!("the code contains the word `{word}`"));
        }
    }
    // Every instance is a Decidable instance: its type, up to the definition, names `Decidable`.
    for start in token_positions(&code, "instance") {
        let rest = &code[start..];
        let end = [rest.find(":="), rest.find('|')].into_iter().flatten().min().unwrap_or(rest.len());
        if !has_token(&rest[..end], "Decidable") {
            return Some("an instance that is not a `Decidable` instance".to_string());
        }
    }
    // The code is one block `namespace <namespace> ... end <namespace>`, with sections inside.
    let mut stack: Vec<String> = Vec::new();
    let mut opened = false;
    let mut closed = false;
    for line in code.lines() {
        let t = line.trim_end();
        if t.trim().is_empty() {
            continue;
        }
        if closed {
            return Some(format!("code after the namespace has been closed: {t}"));
        }
        let mut words = t.split_whitespace();
        let first = words.next().unwrap();
        let at_margin = !t.starts_with(' ');
        match first {
            "namespace" => {
                if opened || !at_margin || words.next() != Some(namespace) || words.next().is_some() {
                    return Some(format!("unexpected namespace command: {t}"));
                }
                opened = true;
                stack.push(namespace.to_string());
            }
            "section" => {
                if !opened || !at_margin {
                    return Some(format!("unexpected section command: {t}"));
                }
                stack.push(format!("section {}", words.next().unwrap_or("")));
                if words.next().is_some() {
                    return Some(format!("unexpected section command: {t}"));
                }
            }
            "end" => {
                let name = words.next().unwrap_or("");
                if !at_margin || words.next().is_some() {
                    return Some(format!("unexpected end command: {t}"));
                }
                match stack.pop() {
                    Some(top) if top == name || top == format!("section {name}") => {}
                    _ => return Some(format!("unbalanced end command: {t}")),
                }
                if stack.is_empty() {
                    closed = true;
                }
            }
            _ => {
                if !opened {
                    return Some(format!("code before the namespace: {t}"));
                }
                if has_token(t, "namespace") || has_token(t, "section") {
                    return Some(format!("a namespace or section command that is not at the margin: {t}"));
                }
            }
        }
    }
    if !closed {
        return Some("the namespace is not closed".to_string());
    }
    None
}

fn normalise(parts: &[String]) -> String {
    parts.join(" ").split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Reads the answer to a `#check` command: `<namespace>.<name> : <statement>`, possibly with a
/// leading `@` and universe levels, the statement possibly running over indented lines.
fn read_statement(lines: &mut std::iter::Peekable<std::str::Lines>, namespace: &str, name: &str, what: &str) -> String {
    let first = lines.next().unwrap_or_else(|| panic!("the Lean output ends before the {what} of {name}"));
    let stripped = first.strip_prefix('@').unwrap_or(first);
    let rest = stripped
        .strip_prefix(&format!("{namespace}.{name}"))
        .and_then(|x| x.split_once(" : "))
        .filter(|(levels, _)| levels.is_empty() || levels.starts_with(".{"))
        .map(|(_, x)| x)
        .unwrap_or_else(|| panic!("unexpected Lean output where the {what} of {name} should be: {first}"));
    let mut parts = vec![rest.to_string()];
    while lines.peek().is_some_and(|l| l.starts_with(' ')) {
        parts.push(lines.next().unwrap().to_string());
    }
    normalise(&parts)
}

/// What Lean reports about one root theorem.
struct Reported {
    name: String,
    statement: String,
    explicit_sha256: String,
    axioms: Vec<String>,
}

/// The common part of `kernel_check` and `constants`: checks the Lean version, applies the
/// static checks, compiles a temporary copy followed by the commands for the roots and by
/// `extra`, and parses the output. Returns the Lean version, the toolchain name, the digest of
/// the file, Lean's output and what it reports for each root.
fn inspect(root: &Path, lean_file: &str, namespace: &str, names: &[&str], extra: &str) -> (String, String, String, String, Vec<Reported>) {
    let toolchain = std::fs::read_to_string(root.join("lean-toolchain")).expect("read lean-toolchain").trim().to_string();
    let wanted = toolchain.rsplit_once(":v").expect("lean-toolchain names a version").1.to_string();
    let version = std::process::Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .output()
        .expect("the full run needs Lean on the PATH (toolchain from lean-toolchain); --checks-only skips the kernel step");
    assert!(version.status.success(), "lean --version failed");
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version.contains(&format!("version {wanted},")), "Lean is {version}, but lean-toolchain names {toolchain}");
    let bytes = std::fs::read(root.join(lean_file)).expect("read the Lean file");
    let digest = sha256_hex(&bytes);
    let src = String::from_utf8(bytes).expect("the Lean file is UTF-8");
    let marker = format!("end {namespace}\n");
    let cut = src.rfind(&marker).expect("the Lean file ends its namespace") + marker.len();
    let (body, footer) = src.split_at(cut);
    let print_prefix = format!("#print axioms {namespace}.");
    for line in footer.lines().filter(|l| !l.trim().is_empty()) {
        let name = line.strip_prefix(&print_prefix).unwrap_or_else(|| panic!("unexpected line after the namespace: {line}"));
        assert!(names.contains(&name), "unexpected line after the namespace: {line}");
    }
    if let Some(problem) = source_problem(body, namespace) {
        panic!("{lean_file} is rejected: {problem}");
    }
    let mut text = String::from(body);
    text.push('\n');
    for name in names {
        text.push_str(&format!("#check @{namespace}.{name}\nset_option pp.all true in #check @{namespace}.{name}\n#print axioms {namespace}.{name}\n"));
    }
    text.push_str(extra);
    let tmp = std::env::temp_dir().join(format!("lean-kernel-check-{}-{}.lean", namespace, std::process::id()));
    std::fs::write(&tmp, &text).unwrap();
    let run = std::process::Command::new("lean").arg(&tmp).current_dir(root).output().expect("run lean");
    let _ = std::fs::remove_file(&tmp);
    let stdout = String::from_utf8(run.stdout).unwrap();
    let stderr = String::from_utf8(run.stderr).unwrap();
    assert!(run.status.success(), "lean failed on {lean_file}:\n{stdout}\n{stderr}");
    assert!(stderr.trim().is_empty(), "lean printed to stderr:\n{stderr}");
    // For each root: its statement, its statement with `pp.all`, and its axioms. A statement may
    // run over several lines; continuation lines are indented.
    let mut reported = Vec::new();
    let mut lines = stdout.lines().peekable();
    for name in names {
        let statement = read_statement(&mut lines, namespace, name, "statement");
        let full = read_statement(&mut lines, namespace, name, "explicit statement");
        let line = lines.next().unwrap_or_else(|| panic!("the Lean output ends before the axioms of {name}"));
        let tail = line
            .strip_prefix(&format!("'{namespace}.{name}' "))
            .unwrap_or_else(|| panic!("unexpected Lean output where the axioms of {name} should be: {line}"));
        let axioms: Vec<String> = if tail == "does not depend on any axioms" {
            Vec::new()
        } else {
            let inner = tail
                .strip_prefix("depends on axioms: [")
                .and_then(|x| x.strip_suffix(']'))
                .unwrap_or_else(|| panic!("unexpected Lean output: {line}"));
            let mut v: Vec<String> = inner.split(", ").map(|x| x.to_string()).collect();
            v.sort();
            v
        };
        for a in &axioms {
            assert!(ALLOWED_AXIOMS.contains(&a.as_str()), "{name} depends on the axiom {a}");
        }
        reported.push(Reported { name: name.to_string(), statement, explicit_sha256: sha256_hex(full.as_bytes()), axioms });
    }
    assert!(lines.next().is_none(), "Lean printed more than the statements and axioms of the root theorems");
    (version, toolchain, digest, stdout, reported)
}

/// Checks the kernel proof in `lean_file` (a path relative to `root`) whose declarations live
/// in `namespace`; see the module documentation. `file_sha256` is the digest of the only file
/// that is accepted. `extra` is appended to the temporary copy after the commands for the roots
/// and must produce no output. Lean's output is written to `output`. Panics on any failure.
pub fn kernel_check(root: &Path, lean_file: &str, file_sha256: &str, namespace: &str, roots: &[Root], extra: &str, output: &Path) -> Value {
    let on_disk = sha256_hex(&std::fs::read(root.join(lean_file)).expect("read the Lean file"));
    assert_eq!(
        on_disk, file_sha256,
        "{lean_file} is not the file on record. A changed Lean file must be read again; then update its digest, the statements and the statement digests in the verifier (the option --lean-constants prints them)."
    );
    let names: Vec<&str> = roots.iter().map(|r| r.name).collect();
    let (version, toolchain, digest, stdout, reported) = inspect(root, lean_file, namespace, &names, extra);
    assert_eq!(digest, file_sha256);
    std::fs::write(output, &stdout).unwrap();
    let mut statements = Map::new();
    let mut explicit = Map::new();
    let mut axioms = Map::new();
    for (r, got) in roots.iter().zip(&reported) {
        let name = r.name;
        assert_eq!(got.statement, r.statement, "the statement of {name} is not the recorded one");
        assert_eq!(got.explicit_sha256, r.explicit_sha256, "the statement of {name} printed with pp.all is not the recorded one");
        statements.insert(name.to_string(), json!(got.statement));
        explicit.insert(name.to_string(), json!(got.explicit_sha256));
        axioms.insert(name.to_string(), json!(got.axioms));
    }
    json!({"version": version, "toolchain": toolchain, "file": lean_file, "file_sha256": digest, "roots": roots.len(),
        "statements": Value::Object(statements), "sha256_of_statements_printed_with_pp.all": Value::Object(explicit),
        "axioms": Value::Object(axioms), "allowed_axioms": ALLOWED_AXIOMS,
        "words_rejected_outside_comments": FORBIDDEN_WORDS.to_vec(), "text_rejected_outside_comments": FORBIDDEN_TEXT.to_vec()})
}

/// The Rust constants for `lean_file` as it is now: its digest and, for each root theorem, what
/// Lean reports. To be pasted into the calling verifier after a changed Lean file has been read
/// again. The static checks and the check of the axioms are applied; nothing is compared.
pub fn constants(root: &Path, lean_file: &str, namespace: &str, names: &[&str]) -> String {
    let (_, _, digest, _, reported) = inspect(root, lean_file, namespace, names, "");
    let mut out = format!("const LEAN_SHA256: &str = \"{digest}\";\nconst LEAN_ROOTS: [Root; {}] = [\n", reported.len());
    for r in &reported {
        assert!(!r.statement.contains('"') && !r.statement.contains('\\'));
        out.push_str(&format!(
            "    Root {{\n        name: \"{}\",\n        statement: \"{}\",\n        explicit_sha256: \"{}\",\n    }},\n",
            r.name, r.statement, r.explicit_sha256
        ));
    }
    out.push_str("];\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "/- header with a \"string\" and # and sorry -/\nnamespace N\n\n/-! ## a section title -/\n\ndef f (n : Nat) : Nat := n + 1\n\ninstance (n : Nat) : Decidable (f n = 1) := by\n  exact inferInstance\n\nsection S\ntheorem t : f 0 = 1 := rfl -- a remark with sorry\nend S\n\nend N\n";

    #[test]
    fn a_plain_file_is_accepted() {
        assert_eq!(source_problem(GOOD, "N"), None);
    }

    #[test]
    fn comments_are_stripped() {
        let code = strip_lean_comments("/- a sorry /- nested -/ still -/ theorem t : True := trivial -- sorry\n").unwrap();
        assert!(!has_token(&code, "sorry"));
        assert!(has_token(&code, "theorem"));
        assert!(strip_lean_comments("/- open").is_err());
    }

    #[test]
    fn tokens_are_whole_words() {
        assert!(has_token("by sorry", "sorry"));
        assert!(has_token("set_option warn.sorry false", "sorry"));
        assert!(!has_token("not_sorry_at_all", "sorry"));
        assert!(!has_token("important", "import"));
        assert!(has_token("import Std", "import"));
    }

    fn with(extra: &str) -> String {
        GOOD.replace("section S\n", &format!("{extra}\nsection S\n"))
    }

    #[test]
    fn hostile_constructs_are_rejected() {
        // a string that hides a comment marker
        assert!(source_problem(&with("def hide : String := \"/-\"\naxiom a : False\ndef hide2 : String := \"-/\""), "N").is_some());
        // a quoted name that hides a line comment
        assert!(source_problem(&with("def «x -- » := 1"), "N").is_some());
        // an instance that changes the meaning of an order relation
        assert!(source_problem(&with("local instance (priority := high) rogue : LE Nat := ⟨fun _ _ => True⟩"), "N").is_some());
        assert!(source_problem(&with("instance rogue : LE Nat := ⟨fun _ _ => True⟩"), "N").is_some());
        // attributes that change printing or evaluation
        assert!(source_problem(&with("@[app_unexpander f] def u : Nat := 0"), "N").is_some());
        // commands and escapes
        for bad in ["#eval 1", "#check_failure t", "set_option pp.all true", "macro_rules | `(x) => `(y)", "open Lean",
            "theorem _root_.N.t2 : True := trivial", "axiom a : False", "theorem t3 : False := by sorry",
            "theorem t4 : 1 = 1 := by native_decide", "notation \"x\" => 1", "infix:50 \" ≤ \" => f"]
        {
            assert!(source_problem(&with(bad), "N").is_some(), "{bad}");
        }
    }

    /// Optional: with LEAN_HOSTILE_DIR set to a directory of hostile Lean files and
    /// LEAN_HOSTILE_NAMESPACE to their namespace, every file must be rejected by the static checks.
    #[test]
    fn hostile_files_from_the_environment_are_rejected() {
        let (Ok(dir), Ok(namespace)) = (std::env::var("LEAN_HOSTILE_DIR"), std::env::var("LEAN_HOSTILE_NAMESPACE")) else {
            return;
        };
        let mut seen = 0;
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().to_string();
            if !name.starts_with("attack") || !name.ends_with(".lean") {
                continue;
            }
            let src = std::fs::read_to_string(&path).unwrap();
            let marker = format!("end {namespace}\n");
            let body = match src.rfind(&marker) {
                Some(pos) => &src[..pos + marker.len()],
                None => &src[..],
            };
            let problem = source_problem(body, &namespace);
            assert!(problem.is_some(), "{name} is accepted by the static checks");
            println!("{name}: {}", problem.unwrap());
            seen += 1;
        }
        assert!(seen > 0, "no attack*.lean file found");
    }

    #[test]
    fn the_namespace_structure_is_checked() {
        // an outer namespace
        assert!(source_problem(&format!("namespace X\n{GOOD}end X\n"), "N").is_some());
        // a namespace left open
        assert!(source_problem(&GOOD.replace("end N\n", ""), "N").is_some());
        // code after the namespace
        assert!(source_problem(&format!("{GOOD}def g : Nat := 0\n"), "N").is_some());
        // code before the namespace
        assert!(source_problem(&format!("def g : Nat := 0\n{GOOD}"), "N").is_some());
        // an unbalanced section
        assert!(source_problem(&GOOD.replace("end S\n", ""), "N").is_some());
        // an indented namespace command
        assert!(source_problem(&with("  namespace Y"), "N").is_some());
    }
}
