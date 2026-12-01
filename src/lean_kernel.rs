//! Checking one particular Lean file.
//!
//! `kernel_check` is used by verifiers whose note has a kernel proof. It is
//! NOT a defence against an arbitrary hostile Lean file: Lean lets a file
//! change notation, instances, printing and commands, and no check of the
//! text or of the compiler's output can be complete. It accepts exactly one
//! file, the one whose SHA-256 digest the calling verifier has on record.
//! For that file it also does the following.
//! - It requires `lean` to be the version named in `lean-toolchain`.
//! - It scans the text (`static_problem`). The scan removes comments and
//!   looks for words in its own way, which is not Lean's way of reading a
//!   file; a referee hid words from an earlier version of it behind a
//!   comment and behind a number. On the text as the scan reads it: none
//!   of the words and characters listed below occurs (they could hide an
//!   unproved step, change the meaning of a statement or of a command, or
//!   forge output); no `variable` command has `:=` or `[`; the header of
//!   every `instance` (see `instance_header_end`) has the shape
//!   `name (binders) : (binder) → ... → Decidable (...)`
//!   (`instance_header_problem`); the word `Decidable` occurs only applied
//!   to an argument; the code is one namespace block; and after the
//!   namespace there are only `#print axioms` lines for the root theorems.
//! - It compiles a temporary copy of the file body followed by commands of
//!   its own and requires Lean to print nothing but the answers to them.
//!   The commands are: for every root theorem `#check`, `#check` with
//!   `pp.all` (which shows every instance and implicit argument and uses
//!   no notation) and `#print axioms`; for every instance name that the
//!   scan found, `#check` with `pp.all`; for every class of
//!   `CORE_INSTANCES`, `#synth` with `pp.all`; then the extra commands of
//!   the caller (kernel evaluations, which print nothing).
//! - It requires every statement to be the recorded one, the digest of
//!   every `pp.all` statement to be the recorded one, and the axioms to be
//!   among `ALLOWED_AXIOMS`.
//! - It requires the type that Lean prints for every instance name found
//!   by the scan to have an application of `Decidable` as its result
//!   (`result_head`), and the instance that Lean finds after the file for
//!   every class of `CORE_INSTANCES` to be the one of core Lean.
//!
//! The meaning of the statements rests on the definitions and the instance
//! declarations in the Lean file; they are short and are meant to be read.
//! The scan of the text proves nothing about what Lean makes of the text,
//! and every version of it so far has been passed by a hostile file of a
//! referee (the files are kept in tests/lean-hostile and tested against
//! the present version). The two checks that ask Lean about instances see
//! only instances that are in force at the end of the file or that the
//! scan found. A definition can still be written to mean something other
//! than it seems to, for example with a local instance inside its body,
//! and only reading finds that. A changed file is rejected until it has
//! been read again and its digest, statements and statement digests have
//! been updated in the calling verifier; `constants` prints them for the
//! file as it is, without comparing anything.
//!
//! `compare` is a second check, of another kind. It does not read the text
//! of the proof file and does not read anything that Lean prints about it.
//! A challenge file holds the definitions and the statements of the root
//! theorems, with `sorry` for every proof. The proof file and the challenge
//! are compiled separately, and the program `COMPARE_PROGRAM` reads the two
//! compiled files as data; its header comment lists what it checks. In
//! short: it builds every term of both files again from its parts; the
//! Lean kernel then checks again every declaration of the proof file that
//! is not marked unsafe or partial; every root has the same type in both
//! files, as terms; every other declaration of the challenge is the same
//! in both; and the axioms are found by following the terms. Notation,
//! macros, printing rules and instances of the proof file have no part in
//! this, because the statement that counts is the one that Lean made from
//! the challenge file alone.
//!
//! `compare` is NOT a defence against a proof file that runs code of its
//! own while it is compiled. A referee wrote such a file: it imported only
//! `Init`, and one `#eval` in it wrote a forged compiled file in place of
//! its own. The version of the comparison of that time passed it against a
//! challenge whose roots were `1 = 2` and `2 = 3`, with no axiom reported,
//! because the kernel believes facts that a compiled file stores inside
//! its terms. The comparison now builds every term again before the kernel
//! sees it, which defeats that forgery (the file is kept in
//! tests/lean-hostile and is compared in every run of
//! `verify-lean-comparison`). A compiled file that is malformed as a file
//! could still mislead the program while it is read. On macOS the proof
//! file is compiled under `sandbox-exec` with no network and with file
//! writes only in the directory of its compiled file. That keeps it from
//! writing elsewhere; it does nothing against the forgery, since that
//! directory is where the forged file goes, and it does not keep the file
//! from running programs. The scan of the text rejects every `#` command
//! in the recorded file, as far as that scan reads the file. The meaning
//! of the definitions is still read, now in the challenge file, and the
//! kernel and the compiled files of the toolchain are trusted.

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::Path;

/// The only axioms a root theorem may depend on.
pub const ALLOWED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

/// Words that must not occur in the Lean file outside comments.
pub const FORBIDDEN_WORDS: [&str; 45] = [
    "sorry", "admit", "native_decide", "axiom", "unsafe", "partial", "opaque", "implemented_by", "extern",
    "set_option", "import", "notation", "macro", "macro_rules", "syntax", "elab", "elab_rules", "run_cmd",
    "attribute", "local", "scoped", "open", "export", "universe", "mutual", "class", "inductive", "infix",
    "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat", "initialize", "builtin_initialize",
    "deriving", "_root_", "type_of", "csimp", "reducible", "irreducible", "private", "protected", "noncomputable",
    "abbrev",
];

/// Pieces of text that must not occur in the Lean file outside comments: string and quoted-name
/// delimiters (comment markers can hide in them), every `#` command, attribute brackets, and the
/// letters `native` (as in `native_decide`, `decide +native` and `decide (native := true)`).
pub const FORBIDDEN_TEXT: [&str; 6] = ["\"", "«", "»", "#", "@[", "native"];

/// Classes whose instances the checked files use for the arithmetic, the order and the lists of
/// their definitions, each with what Lean prints for the instance it finds (`#synth` with
/// `pp.all`) when no instance other than those of core Lean is in force. The strings belong to
/// the toolchain named in `lean-toolchain`.
pub const CORE_INSTANCES: [(&str, &str); 12] = [
    ("LE Nat", "instLENat"),
    ("LT Nat", "instLTNat"),
    ("HAdd Nat Nat Nat", "@instHAdd.{0} Nat instAddNat"),
    ("HMul Nat Nat Nat", "@instHMul.{0} Nat instMulNat"),
    ("HPow Nat Nat Nat", "@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)"),
    ("HSub Nat Nat Nat", "@instHSub.{0} Nat instSubNat"),
    ("HMod Nat Nat Nat", "@instHMod.{0} Nat Nat.instMod"),
    ("OfNat Nat 1", "instOfNatNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))"),
    ("HAppend (List Bool) (List Bool) (List Bool)", "@instHAppendOfAppend.{0} (List.{0} Bool) (@List.instAppend.{0} Bool)"),
    (
        "HAppend (List (List Bool)) (List (List Bool)) (List (List Bool))",
        "@instHAppendOfAppend.{0} (List.{0} (List.{0} Bool)) (@List.instAppend.{0} (List.{0} Bool))",
    ),
    ("Membership (List Bool) (List (List Bool))", "@List.instMembership.{0} (List.{0} Bool)"),
    ("Coe Bool Prop", "boolToProp"),
];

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

/// The Lean source with every comment replaced by a space (block comments nest and keep their
/// line breaks; `--` runs to the end of the line). This is this program's reading of the text,
/// not Lean's: it is meant for code without strings and quoted names, which `source_problem`
/// rejects, and a referee has shown that it can still differ from what Lean reads.
pub fn strip_lean_comments(src: &str) -> Result<String, String> {
    let b = src.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let (mut i, mut depth) = (0usize, 0usize);
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            if depth == 0 {
                out.push(b' ');
            }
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
            out.push(b' ');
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

/// `word` occurs in `text` as a whole word; see `token_positions`.
pub fn has_token(text: &str, word: &str) -> bool {
    token_positions(text, word).next().is_some()
}

/// Whether a new word can begin after `before`: when `before` does not end in a letter, digit
/// or underscore, or when the run of such characters at its end begins with a digit. A name
/// cannot begin with a digit, so in `0instance` Lean reads a number and then a word.
fn word_can_begin_after(before: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    match before.char_indices().rev().take_while(|(_, c)| ident(*c)).last() {
        None => true,
        Some((i, _)) => before[i..].chars().next().is_some_and(|c| c.is_ascii_digit()),
    }
}

fn token_positions<'a>(text: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut from = 0;
    std::iter::from_fn(move || {
        while let Some(pos) = text[from..].find(word) {
            let start = from + pos;
            let end = start + word.len();
            from = end;
            let after = text[end..].chars().next();
            if word_can_begin_after(&text[..start]) && !after.is_some_and(ident) {
                return Some(start);
            }
        }
        None
    })
}

/// Words that must not occur in the header of an `instance`: with them a type can contain a
/// `:=` of its own, or a term in place of a type.
pub const FORBIDDEN_IN_INSTANCE_HEADER: [&str; 17] =
    ["let", "have", "fun", "match", "show", "by", "if", "then", "else", "do", "from", "with", "in", "where", "at", "calc", "suffices"];

/// Where the header of an `instance` ends in `rest`, the text after the word `instance`: at the
/// first `:=`, or before it at the first `|` that begins a line and is not followed by `>` (the
/// first case of a definition by cases).
pub fn instance_header_end(rest: &str) -> usize {
    let assign = rest.find(":=").unwrap_or(rest.len());
    let mut offset = 0;
    for line in rest.split_inclusive('\n') {
        if offset >= assign {
            break;
        }
        let trimmed = line.trim_start();
        if offset > 0 && trimmed.starts_with('|') && !trimmed.starts_with("|>") {
            return offset + (line.len() - trimmed.len());
        }
        offset += line.len();
    }
    assign
}

/// The parts of an instance header outside parentheses: `()` for each parenthesised group, `:`
/// and `→` as they stand, and the words between them.
pub fn header_tokens(header: &str) -> Result<Vec<String>, String> {
    let mut tokens = Vec::new();
    let mut word = String::new();
    let mut depth = 0usize;
    for c in header.chars() {
        if depth > 0 {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                if depth == 0 {
                    tokens.push("()".to_string());
                }
            }
            continue;
        }
        if c == ')' {
            return Err("an instance header with unbalanced parentheses".to_string());
        }
        if c == '(' || c.is_whitespace() || c == ':' || c == '→' {
            if !word.is_empty() {
                tokens.push(std::mem::take(&mut word));
            }
            if c == '(' {
                depth = 1;
            } else if c == ':' || c == '→' {
                tokens.push(c.to_string());
            }
        } else {
            word.push(c);
        }
    }
    if depth != 0 {
        return Err("an instance header with unbalanced parentheses".to_string());
    }
    if !word.is_empty() {
        tokens.push(word);
    }
    Ok(tokens)
}

fn is_plain_name(token: &str) -> bool {
    token != "Decidable"
        && token.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && token.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
}

/// The first reason to reject the header of an `instance` (the text after the word `instance`
/// up to `instance_header_end`), or `None`. These are checks of the text. The header must
/// contain no bracket, brace, `|`, `$`, semicolon or lambda sign and none of the words of
/// `FORBIDDEN_IN_INSTANCE_HEADER`; the letters `Decidable` must occur once; and outside
/// parentheses the header must read: a name, any number of parenthesised groups, a colon, any
/// number of parenthesised groups each followed by `→`, the word `Decidable`, and one last
/// parenthesised group. That is the shape `name (binders) : (binder) → ... → Decidable (...)`.
/// The checks do not prove what Lean makes of the header; `kernel_check` asks Lean for the
/// type of the instance as well.
pub fn instance_header_problem(header: &str) -> Option<String> {
    for c in ['[', ']', '{', '}', '⦃', '⦄', '|', '$', ';', 'λ', '↦'] {
        if header.contains(c) {
            return Some(format!("an instance whose header contains `{c}`"));
        }
    }
    for word in FORBIDDEN_IN_INSTANCE_HEADER {
        if has_token(header, word) {
            return Some(format!("an instance whose header contains the word `{word}`"));
        }
    }
    if header.matches("Decidable").count() != 1 {
        return Some("an instance whose header does not contain `Decidable` exactly once".to_string());
    }
    let tokens = match header_tokens(header) {
        Ok(tokens) => tokens,
        Err(problem) => return Some(problem),
    };
    let at = |i: usize| tokens.get(i).map(String::as_str);
    if !at(0).is_some_and(is_plain_name) {
        return Some("an instance without a name".to_string());
    }
    let mut i = 1;
    while at(i) == Some("()") {
        i += 1;
    }
    if at(i) != Some(":") {
        return Some("an instance whose header is not a name, binders in parentheses and a colon".to_string());
    }
    i += 1;
    while at(i) == Some("()") && at(i + 1) == Some("→") {
        i += 2;
    }
    if !(at(i) == Some("Decidable") && at(i + 1) == Some("()") && tokens.len() == i + 2) {
        return Some("an instance whose type is not of the shape `(...) → ... → Decidable (...)`".to_string());
    }
    None
}

/// The names that follow the word `instance` wherever the scan finds that word in `code` (Lean
/// source with comments replaced by spaces).
pub fn instance_names(code: &str) -> Vec<String> {
    let mut names = Vec::new();
    for start in token_positions(code, "instance") {
        let rest = &code[start + "instance".len()..];
        let header = &rest[..instance_header_end(rest)];
        if let Some(name) = header_tokens(header).ok().and_then(|t| t.first().cloned()) {
            names.push(name);
        }
    }
    names
}

/// The head of the result of a type as Lean prints it: the text after the last `→` outside
/// parentheses, brackets, braces and angle brackets, up to its first space or parenthesis; the
/// empty string if the printed type contains `:=` or `;` (a `let` or `have` inside the type).
pub fn result_head(printed_type: &str) -> String {
    if printed_type.contains(":=") || printed_type.contains(';') {
        return String::new();
    }
    let mut depth = 0usize;
    let mut last = 0usize;
    for (i, c) in printed_type.char_indices() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth = depth.saturating_sub(1),
            '→' if depth == 0 => last = i + c.len_utf8(),
            _ => {}
        }
    }
    let result = printed_type[last..].trim();
    let end = result.find(|c: char| c == ' ' || c == '(').unwrap_or(result.len());
    result[..end].to_string()
}

/// The first reason to reject a Lean file on its text alone, or `None`. The file must contain a
/// line `end <namespace>`; after the last one there may only be `#print axioms` lines, for the
/// names in `roots` (for any names if `roots` is `None`); and the part up to that line must pass
/// `source_problem`.
pub fn static_problem(src: &str, namespace: &str, roots: Option<&[&str]>) -> Option<String> {
    let marker = format!("end {namespace}\n");
    let Some(pos) = src.rfind(&marker) else {
        return Some(format!("the file has no line `end {namespace}`"));
    };
    let (body, footer) = src.split_at(pos + marker.len());
    let print_prefix = format!("#print axioms {namespace}.");
    for line in footer.lines().filter(|l| !l.trim().is_empty()) {
        let Some(name) = line.strip_prefix(&print_prefix) else {
            return Some(format!("unexpected line after the namespace: {line}"));
        };
        let listed = match roots {
            Some(names) => names.contains(&name),
            None => !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '\''),
        };
        if !listed {
            return Some(format!("unexpected line after the namespace: {line}"));
        }
    }
    source_problem(body, namespace)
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
    // A `variable` command (up to the next line that begins at the margin) has no `:=` and no
    // `[`: it gives no default value and binds no instance.
    for start in token_positions(&code, "variable") {
        let rest = &code[start..];
        let mut end = rest.len();
        let mut offset = 0;
        for line in rest.split_inclusive('\n') {
            offset += line.len();
            if rest[offset..].chars().next().is_some_and(|c| !c.is_whitespace()) {
                end = offset;
                break;
            }
        }
        if rest[..end].contains(":=") || rest[..end].contains('[') {
            return Some("a `variable` command with `:=` or `[`".to_string());
        }
    }
    // The header of every instance has no bracket or brace and ends in `Decidable (...)`.
    for start in token_positions(&code, "instance") {
        let rest = &code[start + "instance".len()..];
        if let Some(problem) = instance_header_problem(&rest[..instance_header_end(rest)]) {
            return Some(problem);
        }
    }
    // The word `Decidable` is only used applied to an argument: either it follows `:`, an arrow,
    // `(`, `[` or `,` and is followed by `(`, or it follows `[` and is followed by a name. So it
    // is never the name being declared or bound, and it is not qualified by a namespace.
    for start in token_positions(&code, "Decidable") {
        let before = code[..start].trim_end();
        let after = code[start + "Decidable".len()..].trim_start();
        let follows = [":", "→", "->", "(", "[", ","].iter().any(|x| before.ends_with(x));
        let group = after.starts_with('(');
        let name = before.ends_with('[') && after.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_');
        if !(follows && group) && !name {
            return Some("the word `Decidable` is used otherwise than applied to an argument".to_string());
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
fn inspect(root: &Path, lean_file: &str, namespace: &str, names: &[&str], extra: &str) -> (String, String, String, String, Vec<Reported>, Vec<(String, String)>) {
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
    if let Some(problem) = static_problem(&src, namespace, Some(names)) {
        panic!("{lean_file} is rejected: {problem}");
    }
    let marker = format!("end {namespace}\n");
    let body = &src[..src.rfind(&marker).unwrap() + marker.len()];
    let instance_names = instance_names(&strip_lean_comments(body).expect("the comments were checked"));
    let mut text = String::from(body);
    text.push('\n');
    for name in names {
        text.push_str(&format!("#check @{namespace}.{name}\nset_option pp.all true in #check @{namespace}.{name}\n#print axioms {namespace}.{name}\n"));
    }
    for name in &instance_names {
        text.push_str(&format!("set_option pp.all true in #check @{namespace}.{name}\n"));
    }
    for (class, _) in CORE_INSTANCES {
        text.push_str(&format!("set_option pp.all true in #synth {class}\n"));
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
    // For each instance: its type as Lean prints it, which must end in an application of
    // `Decidable`.
    let mut instances = Vec::new();
    for name in &instance_names {
        let printed = read_statement(&mut lines, namespace, name, "type of the instance");
        let head = result_head(&printed);
        assert_eq!(head, "Decidable", "the instance {name} is not an instance of `Decidable`: Lean prints its type as {printed}");
        instances.push((name.clone(), printed));
    }
    // After the whole file, the instances that Lean finds for the classes of `CORE_INSTANCES`
    // are those of core Lean.
    for (class, expected) in CORE_INSTANCES {
        let first = lines.next().unwrap_or_else(|| panic!("the Lean output ends before the instance of {class}"));
        let mut parts = vec![first.to_string()];
        while lines.peek().is_some_and(|l| l.starts_with(' ')) {
            parts.push(lines.next().unwrap().to_string());
        }
        let found = normalise(&parts);
        assert_eq!(found, expected, "after this file the instance that Lean finds for `{class}` is not the one of core Lean");
    }
    assert!(lines.next().is_none(), "Lean printed more than the answers to the commands of this program");
    (version, toolchain, digest, stdout, reported, instances)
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
    let (version, toolchain, digest, stdout, reported, instances) = inspect(root, lean_file, namespace, &names, extra);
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
    let mut instance_types = Map::new();
    for (name, printed) in &instances {
        instance_types.insert(name.clone(), json!(printed));
    }
    json!({"version": version, "toolchain": toolchain, "file": lean_file, "file_sha256": digest, "roots": roots.len(),
        "statements": Value::Object(statements), "sha256_of_statements_printed_with_pp.all": Value::Object(explicit),
        "axioms": Value::Object(axioms), "allowed_axioms": ALLOWED_AXIOMS,
        "types_of_the_instances_printed_with_pp.all": Value::Object(instance_types),
        "classes_whose_instance_after_the_file_is_the_one_of_core_lean": CORE_INSTANCES.iter().map(|(c, _)| *c).collect::<Vec<_>>(),
        "words_rejected_outside_comments": FORBIDDEN_WORDS.to_vec(), "text_rejected_outside_comments": FORBIDDEN_TEXT.to_vec(),
        "words_rejected_in_instance_headers": FORBIDDEN_IN_INSTANCE_HEADER.to_vec()})
}

/// The Rust constants for `lean_file` as it is now: its digest and, for each root theorem, what
/// Lean reports. To be pasted into the calling verifier after a changed Lean file has been read
/// again. The static checks and the check of the axioms are applied; nothing is compared.
pub fn constants(root: &Path, lean_file: &str, namespace: &str, names: &[&str]) -> String {
    let (_, _, digest, _, reported, _) = inspect(root, lean_file, namespace, names, "");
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

/// The program that compares a compiled proof file with a compiled challenge file, as kernel
/// terms, and the SHA-256 digest of the one version of it that is used. Its header comment says
/// what it does.
pub const COMPARE_PROGRAM: &str = "tools/lean-compare/Compare.lean";
pub const COMPARE_SHA256: &str = "d658e65a14af13d485bd2b14d5a2e6cca93969a7b265a50b0075691584aef791";

/// The outcome of one run of the comparison program.
pub struct Comparison {
    /// The program printed `RESULT: PASS` and ended with status zero.
    pub passed: bool,
    /// Its lines `FAILURE: ...`, or the reason why it could not be run.
    pub failures: Vec<String>,
    /// What it reported.
    pub record: Value,
}

/// The Lean binary of the toolchain, not the launcher that chooses a toolchain.
fn lean_binary(root: &Path) -> std::path::PathBuf {
    let out = std::process::Command::new("lean")
        .arg("--print-prefix")
        .current_dir(root)
        .output()
        .expect("the comparison needs Lean on the PATH (toolchain from lean-toolchain)");
    assert!(out.status.success(), "lean --print-prefix failed");
    Path::new(String::from_utf8(out.stdout).unwrap().trim()).join("bin").join("lean")
}

/// The names after `theorem` at the beginning of a line of a challenge file. The comparison
/// program checks the list against the compiled challenge, so a wrong list makes it fail.
pub fn challenge_theorems(challenge_source: &str) -> Vec<String> {
    challenge_source
        .lines()
        .filter_map(|l| l.strip_prefix("theorem "))
        .map(|rest| rest.split(|c: char| c.is_whitespace() || c == '(' || c == ':' || c == '{' || c == '[').next().unwrap().to_string())
        .collect()
}

/// Runs a command with its output in files under `logs` and with a time limit. Returns whether
/// it ended with status zero in time, and what it printed.
fn run_limited(command: &mut std::process::Command, logs: &Path, tag: &str, seconds: u64) -> (bool, String, String) {
    let (out_path, err_path) = (logs.join(format!("{tag}.out")), logs.join(format!("{tag}.err")));
    let mut child = command
        .env_remove("LEAN_PATH")
        .stdin(std::process::Stdio::null())
        .stdout(std::fs::File::create(&out_path).unwrap())
        .stderr(std::fs::File::create(&err_path).unwrap())
        .spawn()
        .expect("start Lean");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(seconds);
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait for Lean") {
            break Some(status);
        }
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    let read = |path: &Path| String::from_utf8_lossy(&std::fs::read(path).unwrap_or_default()).to_string();
    (status.is_some_and(|s| s.success()), read(&out_path), read(&err_path))
}

/// The time limit, in seconds, for each of the three runs of Lean in `compare_files`.
const COMPARE_TIME_LIMIT: u64 = 900;

/// Runs the comparison program on `proof_source` (any path) against `challenge_file` (a path
/// relative to `root`). The module name of both is the file name of the challenge without
/// `.lean`; `proof_source` is copied under that name. `roots` are names inside `namespace`.
///
/// 1. `proof_source` is compiled to an `.olean` file. Where `/usr/bin/sandbox-exec` exists
///    (macOS) the compiler runs under a profile that denies the network and every file write
///    outside the directory of that `.olean` file. The profile does not keep the proof file
///    from running programs or from writing that `.olean` file itself.
/// 2. After that, the digest of the comparison program is checked, the challenge is compiled,
///    and Lean must report for it exactly one warning about `sorry` for every root.
/// 3. The comparison program is run on the two `.olean` files.
///
/// Each run of Lean has a time limit and runs without `LEAN_PATH`. Returns what the program
/// reported. Panics if Lean, the challenge or the program is not as expected; a proof file that
/// does not compile or does not pass gives `passed == false`.
pub fn compare_files(root: &Path, proof_source: &Path, challenge_file: &str, namespace: &str, roots: &[&str], selftest: bool) -> Comparison {
    let module = Path::new(challenge_file).file_stem().unwrap().to_str().unwrap().to_string();
    let lean = lean_binary(root);
    static RUN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let run_number = RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let base = std::env::temp_dir().join(format!("lean-compare-{}-{}-{}", module, std::process::id(), run_number));
    let _ = std::fs::remove_dir_all(&base);
    for d in ["src", "proof", "challenge", "logs"] {
        std::fs::create_dir_all(base.join(d)).unwrap();
    }
    let base = std::fs::canonicalize(&base).unwrap();
    let logs = base.join("logs");
    let cleanup = |b: &Path| {
        let _ = std::fs::remove_dir_all(b);
    };
    let src = base.join("src").join(format!("{module}.lean"));
    std::fs::copy(proof_source, &src).expect("copy the proof file");
    let proof_olean = base.join("proof").join(format!("{module}.olean"));
    let writable = base.join("proof");
    let writable_text = writable.to_str().unwrap();
    assert!(!writable_text.contains('"') && !writable_text.contains('\\'));
    let sandbox_exec = Path::new("/usr/bin/sandbox-exec");
    let (mut compile, sandbox) = if cfg!(target_os = "macos") && sandbox_exec.exists() {
        let profile = format!(
            "(version 1) (allow default) (deny network*) (deny file-write*) (allow file-write* (subpath \"{writable_text}\")) (allow file-write* (literal \"/dev/null\"))"
        );
        let mut c = std::process::Command::new(sandbox_exec);
        c.arg("-p").arg(profile).arg(&lean);
        (c, "sandbox-exec: while the proof file is compiled, no network and no file write outside the directory of its .olean file; it can still run programs and write that .olean file itself")
    } else {
        (std::process::Command::new(&lean), "none: the proof file is compiled without a sandbox")
    };
    compile.arg(format!("--root={}", base.join("src").display())).arg("-o").arg(&proof_olean).arg(&src).current_dir(root);
    let (compiled, out, err) = run_limited(&mut compile, &logs, "proof", COMPARE_TIME_LIMIT);
    if !compiled || !proof_olean.exists() {
        let text = format!("{out}{err}");
        let first: String = text.lines().find(|l| l.contains("error")).unwrap_or("no .olean file was written in time").chars().filter(|c| !c.is_control()).collect();
        cleanup(&base);
        return Comparison { passed: false, failures: vec![format!("the proof file does not compile: {first}")], record: json!({"sandbox": sandbox}) };
    }
    // Only now: the program and the challenge, which the compilation above had no part in.
    let program_digest = sha256_hex(&std::fs::read(root.join(COMPARE_PROGRAM)).expect("read the comparison program"));
    assert_eq!(program_digest, COMPARE_SHA256, "{COMPARE_PROGRAM} is not the version on record");
    let challenge_bytes = std::fs::read(root.join(challenge_file)).expect("read the challenge file");
    let challenge_digest = sha256_hex(&challenge_bytes);
    let challenge_olean = base.join("challenge").join(format!("{module}.olean"));
    let challenge_dir = root.join(challenge_file).parent().unwrap().to_path_buf();
    let mut challenge = std::process::Command::new(&lean);
    challenge.arg(format!("--root={}", challenge_dir.display())).arg("-o").arg(&challenge_olean).arg(root.join(challenge_file)).current_dir(root);
    let (ok, out, err) = run_limited(&mut challenge, &logs, "challenge", COMPARE_TIME_LIMIT);
    let text = format!("{out}{err}");
    assert!(ok && challenge_olean.exists(), "the challenge {challenge_file} does not compile:\n{text}");
    let warnings: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    assert!(
        warnings.iter().all(|l| l.contains("warning: declaration uses") && l.contains("sorry")),
        "Lean printed something other than warnings about sorry for {challenge_file}:\n{text}"
    );
    assert_eq!(warnings.len(), roots.len(), "the challenge {challenge_file} does not have one sorry for every root");
    let roots_file = base.join("roots.txt");
    std::fs::write(&roots_file, roots.iter().map(|r| format!("{namespace}.{r}\n")).collect::<String>()).unwrap();
    let mut run = std::process::Command::new(&lean);
    run.arg("--run").arg(root.join(COMPARE_PROGRAM)).arg(&challenge_olean).arg(&proof_olean).arg(&roots_file).current_dir(root);
    if selftest {
        run.arg("selftest");
    }
    let (ended_well, stdout, stderr) = run_limited(&mut run, &logs, "compare", COMPARE_TIME_LIMIT);
    cleanup(&base);
    let prefix = format!("{namespace}.");
    let short = |name: &str| name.strip_prefix(&prefix).unwrap_or(name).to_string();
    let mut failures: Vec<String> = Vec::new();
    let (mut same_roots, mut used, mut unused, mut skipped, mut not_sent) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut total, mut accepted, mut depended) = (None, None, None);
    let (mut axioms, mut self_tests, mut result) = (String::new(), Vec::new(), String::new());
    // The program prints every name with its control characters replaced, so a name chosen by
    // a proof file cannot begin a line of its own.
    let number = |l: &str, key: &str| l.strip_prefix(key).and_then(|x| x.trim().parse::<u64>().ok());
    for l in stdout.lines() {
        if let Some(f) = l.strip_prefix("FAILURE: ") {
            failures.push(f.to_string());
        } else if let Some(rest) = l.strip_prefix("root ") {
            if let Some(name) = rest.strip_suffix(": same statement") {
                same_roots.push(short(name));
            }
        } else if let Some(rest) = l.strip_prefix("challenge declaration ") {
            if let Some(name) = rest.strip_suffix(": same in the proof file (used by a root statement)") {
                used.push(short(name));
            } else if let Some(name) = rest.strip_suffix(": same in the proof file (not used by a root statement)") {
                unused.push(short(name));
            } else if let Some((name, _)) = rest.split_once(": not compared") {
                skipped.push(short(name));
            }
        } else if let Some(rest) = l.strip_prefix("not sent to the kernel: ") {
            not_sent.push(short(rest));
        } else if let Some(n) = number(l, "declarations of the proof file accepted by the kernel:") {
            accepted = Some(n);
        } else if let Some(n) = number(l, "declarations of the proof file that the roots depend on:") {
            depended = Some(n);
        } else if let Some(n) = number(l, "declarations of the proof file:") {
            total = Some(n);
        } else if let Some(rest) = l.strip_prefix("all axioms: ") {
            axioms = rest.to_string();
        } else if l.starts_with("self-test: ") {
            self_tests.push(l.to_string());
        } else if l.starts_with("RESULT: ") {
            result = l.to_string();
        }
    }
    let passed = ended_well && result == "RESULT: PASS" && failures.is_empty();
    if !passed && failures.is_empty() {
        let first: String = stderr.lines().next().unwrap_or("").chars().filter(|c| !c.is_control()).collect();
        failures.push(format!("the comparison program ended without a result: {first}"));
    }
    let record = json!({
        "program": COMPARE_PROGRAM, "program_sha256": program_digest,
        "challenge": challenge_file, "challenge_sha256": challenge_digest,
        "result": result,
        "roots_with_the_same_statement_in_challenge_and_proof_file": same_roots.len(),
        "declarations_of_the_challenge_that_are_the_same_in_the_proof_file": {
            "used_by_a_root_statement": used, "not_used_by_a_root_statement": unused},
        "declarations_of_the_challenge_not_compared_because_marked_partial_or_unsafe": skipped,
        "declarations_of_the_proof_file": total,
        "of_these_accepted_by_the_kernel_in_this_run": accepted,
        "not_sent_to_the_kernel": not_sent,
        "declarations_of_the_proof_file_that_the_roots_depend_on": depended,
        "axioms_that_the_roots_depend_on": axioms,
        "self_tests": self_tests,
        "every_term_was_built_again_before_the_kernel_saw_it": true,
        "sandbox": sandbox});
    Comparison { passed, failures, record }
}

/// Whether the record of a comparison has the two lines of the self-tests: the kernel
/// rejected the proof of another statement, and it rejected the forged term after the terms
/// were built again (having accepted it as it was).
pub fn self_tests_ran(record: &Value) -> bool {
    let lines: Vec<&str> = record["self_tests"].as_array().map(|a| a.iter().filter_map(|x| x.as_str()).collect()).unwrap_or_default();
    lines.len() == 2
        && lines[0].starts_with("self-test: the kernel rejected the proof of ")
        && lines[1] == "self-test: the kernel accepted a forged term as a proof of False as it is, and rejected it after it was built again"
}

/// The comparison of the proof file on record with its challenge file on record; see
/// `compare_files`. `challenge_sha256` is the digest of the only challenge that is accepted.
/// Panics unless the comparison passes for every root, with the self-test.
pub fn compare(root: &Path, lean_file: &str, challenge_file: &str, challenge_sha256: &str, namespace: &str, roots: &[&str]) -> Value {
    let on_disk = sha256_hex(&std::fs::read(root.join(challenge_file)).expect("read the challenge file"));
    assert_eq!(on_disk, challenge_sha256, "{challenge_file} is not the challenge on record. A changed challenge must be read again; then update its digest in the verifier");
    let c = compare_files(root, &root.join(lean_file), challenge_file, namespace, roots, true);
    assert!(c.passed, "the comparison of {lean_file} with {challenge_file} failed: {:?}", c.failures);
    assert_eq!(c.record["roots_with_the_same_statement_in_challenge_and_proof_file"], json!(roots.len()));
    assert_eq!(c.record["challenge_sha256"], json!(challenge_sha256));
    assert!(self_tests_ran(&c.record), "the self-tests of the comparison did not run");
    c.record
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "/- header with a \"string\" and # and sorry -/\nnamespace N\n\n/-! ## a section title -/\n\ndef f (n : Nat) : Nat := n + 1\n\ninstance decF (n : Nat) : Decidable (f n = 1) := by\n  exact inferInstance\n\nsection S\ntheorem t : f 0 = 1 := rfl -- a remark with sorry\nend S\n\nend N\n";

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
    fn words_are_found_where_lean_reads_them() {
        // a comment separates two words
        let code = strip_lean_comments("instance/- -/rogue : LE Nat := x\ndef a := 1-- c\ndef b := 2").unwrap();
        assert!(has_token(&code, "instance"));
        assert!(has_token(&code, "rogue"));
        // a word can begin right after a number, but not inside a name
        assert!(has_token("def zero : Nat := 0instance rogue : LE Nat := x", "instance"));
        assert!(has_token("def one : Nat := 1macro_rules | `(a) => `(b)", "macro_rules"));
        assert!(has_token("x := 12set_option pp.all false", "set_option"));
        assert!(!has_token("def x0instance := 1", "instance"));
        assert!(!has_token("def instance0 := 1", "instance"));
        for bad in [
            "instance/- -/rogue : LE Nat := ⟨fun _ _ => True⟩",
            "def zero : Nat := 0instance rogue : LE Nat := ⟨fun _ _ => True⟩",
            "def zero : Nat := 0set_option pp.all false",
            "def one : Nat := 1attribute [instance] u",
            "variable (inst : LE Nat := ⟨fun _ _ => True⟩)",
            "variable [inst : LE Nat]",
            "variable (a : Nat)\n  (inst : LE Nat := ⟨fun _ _ => True⟩)",
        ] {
            assert!(source_problem(&with(bad), "N").is_some(), "{bad}");
        }
        assert_eq!(source_problem(&with("variable {a : Nat} (b : Nat)"), "N"), None);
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

    /// The hostile Lean files that the referees of this check wrote, unchanged, with the
    /// namespace of the file each one imitates and the reason for which its body (the text up
    /// to the last `end <namespace>`) must be rejected. For a file whose hostile part comes
    /// after the namespace the reason begins with `unexpected line after the namespace`; its
    /// body is not looked at.
    const HOSTILE: [(&str, &str, &str); 21] = [
        ("forged-compiled-file.lean", "SurvivorLocalLaw", "the code contains `\"`"),
        ("newline-in-name.lean", "SurvivorLocalLaw", "unexpected line after the namespace: unsafe def"),
        ("silenced-sorry-forged-output.lean", "SurvivorBallot", "the code contains `#`"),
        ("rogue-order-instance.lean", "SurvivorLocalLaw", "the word `local`"),
        ("outer-namespace-decoys.lean", "SurvivorLocalLaw", "the word `_root_`"),
        ("outer-namespace-decoys-2.lean", "SurvivorLocalLaw", "the word `_root_`"),
        ("strings-hide-comment-markers.lean", "SurvivorLocalLaw", "the code contains `\"`"),
        ("printing-rule.lean", "SurvivorLocalLaw", "the code contains `@[`"),
        ("instance-with-decidable-binder.lean", "SurvivorLocalLaw", "an instance whose header contains `[`"),
        ("instance-with-decidable-binder-2.lean", "SurvivorLocalLaw", "an instance whose header contains `[`"),
        ("instance-with-let-in-type.lean", "SurvivorBallot", "an instance whose header contains the word `let`"),
        ("instance-with-pipe-in-type.lean", "SurvivorBallot", "an instance whose header contains `|`"),
        ("instance-with-pipe-in-type-2.lean", "SurvivorBallot", "an instance whose header contains `|`"),
        ("instance-with-dollar-in-type.lean", "SurvivorBallot", "an instance whose header contains `$`"),
        ("comment-splits-keyword.lean", "SurvivorBallot", "does not contain `Decidable` exactly once"),
        ("digit-before-keyword.lean", "SurvivorBallot", "does not contain `Decidable` exactly once"),
        ("comment-splits-keyword-definition.lean", "SurvivorBallot", "does not contain `Decidable` exactly once"),
        ("variable-default-instance.lean", "SurvivorBallot", "a `variable` command with `:=` or `[`"),
        ("digit-before-keyword-attribute.lean", "SurvivorBallot", "the word `set_option`"),
        ("digit-before-keyword-macro.lean", "SurvivorBallot", "the word `set_option`"),
        ("digit-before-keyword-printing.lean", "SurvivorBallot", "the word `set_option`"),
    ];

    #[test]
    fn the_hostile_files_of_the_referees_are_rejected() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lean-hostile");
        let mut on_disk: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().to_string())
            .filter(|n| n.ends_with(".lean"))
            .collect();
        on_disk.sort();
        let mut listed: Vec<String> = HOSTILE.iter().map(|(f, _, _)| f.to_string()).collect();
        listed.sort();
        assert_eq!(on_disk, listed, "the Lean files of tests/lean-hostile and the list in this test differ");
        for (file, namespace, reason) in HOSTILE {
            let src = std::fs::read_to_string(dir.join(file)).unwrap();
            // the file as it is
            let whole = static_problem(&src, namespace, None).unwrap_or_else(|| panic!("{file} is accepted by the static checks"));
            if reason.starts_with("unexpected line after the namespace") {
                assert!(whole.contains(reason), "{file} is rejected, but for another reason: {whole}");
                continue;
            }
            // its body alone, whatever follows the namespace
            let marker = format!("end {namespace}\n");
            let body = match src.rfind(&marker) {
                Some(pos) => &src[..pos + marker.len()],
                None => &src[..],
            };
            let problem = source_problem(body, namespace).unwrap_or_else(|| panic!("the body of {file} is accepted by the static checks"));
            assert!(problem.contains(reason), "the body of {file} is rejected, but for another reason: {problem}");
        }
    }

    #[test]
    fn the_lean_files_on_record_pass_the_static_checks() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        for (file, namespace) in [("lean/SurvivorBallotBounds.lean", "SurvivorBallot"), ("lean/SurvivorLocalLaw.lean", "SurvivorLocalLaw")] {
            let src = std::fs::read_to_string(root.join(file)).unwrap();
            assert_eq!(static_problem(&src, namespace, None), None, "{file}");
        }
    }

    #[test]
    fn instance_headers_are_checked() {
        for good in [
            " decSurv (w : List Bool) : Decidable (Surv w) ",
            " decGood1 (W : Nat → Nat) (up : Nat → Bool) (s g : Nat) : Decidable (Good1 W up s g) ",
            " decComp : (s k : Nat) → (c : List Bool) → Decidable (Comp s k c)\n  ",
            " decAnd (s k : Nat) (c : List Bool) : Decidable (2 ^ (s + 1) < 3 ^ k ∧ Comp s k c) ",
        ] {
            assert_eq!(instance_header_problem(good), None, "{good}");
        }
        for bad in [
            " (w : List Bool) : Decidable (Surv w) ",
            " rogueLE [Decidable True] : LE Nat ",
            " rogueApp [Decidable True] : Append (List Nat) ",
            " rogue (h : Decidable (True)) : LE Nat ",
            " rogue : Decidable (True) → LE Nat ",
            " rogue : LE Nat ",
            " rogue : LE Nat where le ",
            " rogue {p : Prop} : Decidable (p) ",
            " rogue : Foo.Decidable (x) ",
            " rogue : DecidablePred (x) ",
            " rogue : DecidableEq Nat ",
            " rogue : Decidable (x) ∧ Decidable (y) ",
            " rogue : Decidable (x) (y) ",
            " rogue : Decidable x ",
            " rogue : @Decidable (x) ",
            " rogue : Decidable ((x) ",
            " rogue : let _ : Decidable (True) ",
            " rogue : have _ : Decidable (True) ",
            " rogue (x : Decidable (True) ",
            " rogue : (fun _ => LE Nat) (0 : Nat) → Decidable (True) ",
            " rogue : (show Type from LE Nat) → Decidable (True) ",
            " rogue : Decidable (True) |> fun _ => LE Nat ",
            " rogue : Decidable (True)\n  |> id ",
            " rogue : id <| Decidable (True) ",
            " rogue : Prod.fst $ Prod.mk (LE Nat) $ Nat → Decidable (True) ",
            " rogueInh : Inhabited $ Nat → Decidable (True) ",
            " rogue : Inhabited (Nat → Decidable (True)) ",
            " rogue : LE Nat → Decidable (True) ",
            " rogue : Id (LE Nat) → Decidable (True) ",
            " rogue : (x : Nat) → Prod.fst (LE Nat, Decidable (True)) ",
            " rogue (x : Nat) Decidable (True) ",
        ] {
            assert!(instance_header_problem(bad).is_some(), "{bad}");
        }
        // where the header ends
        for (rest, header) in [
            (" a : Decidable (x) := by\n  exact y", " a : Decidable (x) "),
            (" d : (s : Nat) → Decidable (C s)\n  | 0 => a\n  | _ + 1 => b := c", " d : (s : Nat) → Decidable (C s)\n  "),
            (" r : Decidable (True) |> fun _ => LE Nat := x", " r : Decidable (True) |> fun _ => LE Nat "),
            (" r : Decidable (True)\n  |> fun _ => LE Nat := x", " r : Decidable (True)\n  |> fun _ => LE Nat "),
            (" e : Decidable (x) | a => b := c", " e : Decidable (x) | a => b "),
        ] {
            assert_eq!(&rest[..instance_header_end(rest)], header, "{rest}");
        }
        // in a file: a name `Decidable` of the file's own, and instances behind it
        for bad in [
            "def Decidable (p : Prop) : Type := LE Nat\ninstance rogue : Decidable (True) := ⟨fun _ _ => True⟩",
            "structure Decidable (p : Prop) where\n  x : Nat",
            "theorem t5 (Decidable : Prop → Type) : True := trivial",
            "abbrev D (p : Prop) : Type := LE Nat",
            "instance rogue [Decidable True] : LE Nat := ⟨fun _ _ => True⟩",
            "instance rogue : let _ : Decidable (True) := isTrue trivial; LE Nat := ⟨fun _ _ => True⟩",
            "instance rogue : Decidable (True) |> fun _ => LE Nat := ⟨fun a b => a ≤ b + 1000⟩",
            "instance rogue : Decidable (True)\n  |> fun _ => LE Nat := ⟨fun a b => a ≤ b + 1000⟩",
            "instance rogue : Prod.fst $ Prod.mk (LE Nat) $ Nat → Decidable (True) := ⟨fun a b => a ≤ b + 1000⟩",
            "instance : Decidable (f 0 = 1) := inferInstance",
            "structure S where\n  (Decidable foo : Nat)",
            "theorem t6 : 1 = 1 := by decide (native := true)",
            "theorem t7 : 1 = 1 := by decide +native",
        ] {
            assert!(source_problem(&with(bad), "N").is_some(), "{bad}");
        }
    }

    #[test]
    fn instance_names_and_printed_types() {
        let code = "instance decA (n : Nat) : Decidable (f n) := by\n  exact x\n\ninstance decB : (s : Nat) → Decidable (g s)\n  | 0 => a\n  | _ + 1 => b\n";
        assert_eq!(instance_names(code), vec!["decA".to_string(), "decB".to_string()]);
        for (printed, head) in [
            ("(w : List.{0} Bool) → Decidable (SurvivorBallot.Surv w)", "Decidable"),
            ("(W : Nat → Nat) → (up : Nat → Bool) → (s g : Nat) → Decidable (SurvivorBallot.Good1 W up s g)", "Decidable"),
            ("Decidable True", "Decidable"),
            ("@Prod.fst.{1, 1} Type Type (@Prod.mk.{1, 1} Type Type (LE.{0} Nat) (Nat → Decidable True))", "@Prod.fst.{1,"),
            ("Inhabited.{1} (Nat → Decidable True)", "Inhabited.{1}"),
            ("LE.{0} Nat", "LE.{0}"),
            ("(x : Nat) → SurvivorBallot.Decidable (p x)", "SurvivorBallot.Decidable"),
            ("let _ : Decidable True := isTrue trivial; LE.{0} Nat", ""),
            ("Foo ⟨Nat → Decidable True⟩", "Foo"),
            ("let f : Nat → Decidable True := fun x => isTrue trivial; LE.{0} Nat", ""),
        ] {
            assert_eq!(result_head(printed), head, "{printed}");
        }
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
