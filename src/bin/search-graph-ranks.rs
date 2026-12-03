//! Rust pair of `search_graph_ranks.py`: exact SMT search for an eventual affine rank on
//! undirected Collatz edges, through the C API of the same Z3 library that the Python package
//! uses. The solver results are not Lean proofs.
//!
//! Needs the `z3` feature and a linkable libz3 (see report). The expressions are built with the
//! same C calls, in the same order, as the Python API makes: binary `Z3_mk_mul`/`Z3_mk_add`/
//! `Z3_mk_sub` over two arguments, Python ints coerced to Real numerals with `Z3_mk_numeral`.

use std::ffi::{CStr, CString, c_char, c_int, c_uint, c_void};
use std::fmt::Write as _;
use std::process::ExitCode;
use std::time::Instant;

use collatz_search::python_float;
use sha2::{Digest, Sha256};

type Ptr = *mut c_void;

#[link(name = "z3")]
unsafe extern "C" {
    fn Z3_mk_config() -> Ptr;
    fn Z3_del_config(c: Ptr);
    fn Z3_mk_context_rc(c: Ptr) -> Ptr;
    fn Z3_set_ast_print_mode(c: Ptr, mode: c_int);
    fn Z3_inc_ref(c: Ptr, a: Ptr);
    fn Z3_dec_ref(c: Ptr, a: Ptr);
    fn Z3_get_version(major: *mut c_uint, minor: *mut c_uint, build: *mut c_uint, rev: *mut c_uint);
    fn Z3_mk_string_symbol(c: Ptr, s: *const c_char) -> Ptr;
    fn Z3_mk_real_sort(c: Ptr) -> Ptr;
    fn Z3_mk_bool_sort(c: Ptr) -> Ptr;
    fn Z3_mk_const(c: Ptr, s: Ptr, sort: Ptr) -> Ptr;
    fn Z3_mk_numeral(c: Ptr, numeral: *const c_char, sort: Ptr) -> Ptr;
    fn Z3_mk_add(c: Ptr, n: c_uint, args: *const Ptr) -> Ptr;
    fn Z3_mk_mul(c: Ptr, n: c_uint, args: *const Ptr) -> Ptr;
    fn Z3_mk_sub(c: Ptr, n: c_uint, args: *const Ptr) -> Ptr;
    fn Z3_mk_ge(c: Ptr, a: Ptr, b: Ptr) -> Ptr;
    fn Z3_mk_lt(c: Ptr, a: Ptr, b: Ptr) -> Ptr;
    fn Z3_mk_eq(c: Ptr, a: Ptr, b: Ptr) -> Ptr;
    fn Z3_mk_and(c: Ptr, n: c_uint, args: *const Ptr) -> Ptr;
    fn Z3_mk_or(c: Ptr, n: c_uint, args: *const Ptr) -> Ptr;
    fn Z3_mk_params(c: Ptr) -> Ptr;
    fn Z3_params_inc_ref(c: Ptr, p: Ptr);
    fn Z3_params_dec_ref(c: Ptr, p: Ptr);
    fn Z3_solver_dec_ref(c: Ptr, s: Ptr);
    fn Z3_model_dec_ref(c: Ptr, m: Ptr);
    fn Z3_ast_vector_dec_ref(c: Ptr, v: Ptr);
    fn Z3_params_set_uint(c: Ptr, p: Ptr, k: Ptr, v: c_uint);
    fn Z3_mk_solver(c: Ptr) -> Ptr;
    fn Z3_solver_inc_ref(c: Ptr, s: Ptr);
    fn Z3_solver_set_params(c: Ptr, s: Ptr, p: Ptr);
    fn Z3_solver_assert_and_track(c: Ptr, s: Ptr, a: Ptr, p: Ptr);
    fn Z3_solver_to_string(c: Ptr, s: Ptr) -> *const c_char;
    fn Z3_solver_check_assumptions(c: Ptr, s: Ptr, n: c_uint, assumptions: *const Ptr) -> c_int;
    fn Z3_solver_get_unsat_core(c: Ptr, s: Ptr) -> Ptr;
    fn Z3_solver_get_model(c: Ptr, s: Ptr) -> Ptr;
    fn Z3_solver_get_reason_unknown(c: Ptr, s: Ptr) -> *const c_char;
    fn Z3_ast_vector_inc_ref(c: Ptr, v: Ptr);
    fn Z3_ast_vector_size(c: Ptr, v: Ptr) -> c_uint;
    fn Z3_ast_vector_get(c: Ptr, v: Ptr, i: c_uint) -> Ptr;
    fn Z3_model_inc_ref(c: Ptr, m: Ptr);
    fn Z3_model_eval(c: Ptr, m: Ptr, t: Ptr, completion: bool, v: *mut Ptr) -> bool;
    fn Z3_is_numeral_ast(c: Ptr, a: Ptr) -> bool;
    fn Z3_get_numeral_string(c: Ptr, a: Ptr) -> *const c_char;
    fn Z3_is_app(c: Ptr, a: Ptr) -> bool;
    fn Z3_get_app_num_args(c: Ptr, a: Ptr) -> c_uint;
    fn Z3_get_app_decl(c: Ptr, a: Ptr) -> Ptr;
    fn Z3_get_decl_name(c: Ptr, d: Ptr) -> Ptr;
    fn Z3_get_symbol_string(c: Ptr, s: Ptr) -> *const c_char;
}

const PRINT_SMTLIB2_COMPLIANT: c_int = 2;
const L_FALSE: c_int = -1;
const L_UNDEF: c_int = 0;
const L_TRUE: c_int = 1;

const DEFAULT_MODULI: [u64; 22] =
    [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 96, 108, 128, 144];

fn text(p: *const c_char) -> String {
    assert!(!p.is_null(), "Z3 returned a null string");
    // SAFETY: Z3 returns a NUL-terminated string that stays valid until its next call.
    unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
}

fn cstr(s: &str) -> CString {
    CString::new(s).expect("no NUL in names")
}

struct Ctx(Ptr, std::cell::RefCell<Vec<Ptr>>);

impl Ctx {
    fn new() -> Ctx {
        // SAFETY: plain construction calls, as in z3.Context.__init__.
        unsafe {
            let conf = Z3_mk_config();
            let ctx = Z3_mk_context_rc(conf);
            Z3_set_ast_print_mode(ctx, PRINT_SMTLIB2_COMPLIANT);
            Z3_del_config(conf);
            Ctx(ctx, std::cell::RefCell::new(Vec::new()))
        }
    }

    /// Keeps an AST alive for the whole run (the context uses reference counting).
    fn keep(&self, a: Ptr) -> Ptr {
        assert!(!a.is_null());
        // SAFETY: `a` was just made in this context.
        unsafe { Z3_inc_ref(self.0, a) };
        self.1.borrow_mut().push(a);
        a
    }

    fn sym(&self, name: &str) -> Ptr {
        let c = cstr(name);
        // SAFETY: valid context and C string.
        unsafe { Z3_mk_string_symbol(self.0, c.as_ptr()) }
    }

    /// `z3.Real(name)`.
    fn real(&self, name: &str) -> Ptr {
        // SAFETY: valid context.
        unsafe { self.keep(Z3_mk_const(self.0, self.sym(name), Z3_mk_real_sort(self.0))) }
    }

    /// `z3.Bool(name)`.
    fn boolean(&self, name: &str) -> Ptr {
        // SAFETY: valid context.
        unsafe { self.keep(Z3_mk_const(self.0, self.sym(name), Z3_mk_bool_sort(self.0))) }
    }

    /// The coercion of a Python int to a Real (`RealVal(str(n))`).
    fn num(&self, n: u64) -> Ptr {
        let c = cstr(&n.to_string());
        // SAFETY: valid context.
        unsafe { self.keep(Z3_mk_numeral(self.0, c.as_ptr(), Z3_mk_real_sort(self.0))) }
    }

    fn bin(&self, f: unsafe extern "C" fn(Ptr, c_uint, *const Ptr) -> Ptr, a: Ptr, b: Ptr) -> Ptr {
        let args = [a, b];
        // SAFETY: two valid arguments.
        unsafe { self.keep(f(self.0, 2, args.as_ptr())) }
    }

    fn cmp(&self, f: unsafe extern "C" fn(Ptr, Ptr, Ptr) -> Ptr, a: Ptr, b: Ptr) -> Ptr {
        // SAFETY: valid arguments.
        unsafe { self.keep(f(self.0, a, b)) }
    }

    fn many(&self, f: unsafe extern "C" fn(Ptr, c_uint, *const Ptr) -> Ptr, args: &[Ptr]) -> Ptr {
        let n = c_uint::try_from(args.len()).expect("argument count fits");
        // SAFETY: the slice holds valid ASTs.
        unsafe { self.keep(f(self.0, n, args.as_ptr())) }
    }

    /// Python `str(x)` for the values that occur: a numeral prints as `Z3_get_numeral_string`
    /// (`1`, `-3/2`, `1/3`; z3printer `pp_int`/`pp_rational` with decimals off) and an
    /// uninterpreted constant by its name (`class_5`, `a_2`). Anything else stops the run.
    fn show(&self, a: Ptr) -> Result<String, String> {
        // SAFETY: `a` is an AST of this context.
        unsafe {
            if Z3_is_numeral_ast(self.0, a) {
                return Ok(text(Z3_get_numeral_string(self.0, a)));
            }
            if Z3_is_app(self.0, a) && Z3_get_app_num_args(self.0, a) == 0 {
                let decl = Z3_get_app_decl(self.0, a);
                return Ok(text(Z3_get_symbol_string(self.0, Z3_get_decl_name(self.0, decl))));
            }
        }
        Err("cannot print this value like z3printer does (only numerals and constants are handled)".to_string())
    }
}

struct Case {
    modulus: u64,
    refinement: u64,
    status: &'static str,
    seconds: f64,
    smt_sha256: String,
    unsat_core: Option<Vec<String>>,
    coefficients: Option<Vec<[String; 2]>>,
    reason: Option<String>,
}

fn solve(ctx: &Ctx, modulus: u64, timeout: u64) -> Result<Case, String> {
    let overflow = || "integer overflow".to_string();
    let refinement = modulus.checked_mul(6).ok_or_else(overflow)?;
    let count = usize::try_from(modulus).map_err(|_| overflow())?;
    let slopes: Vec<Ptr> = (0..count).map(|i| ctx.real(&format!("a_{i}"))).collect();
    let offsets: Vec<Ptr> = (0..count).map(|i| ctx.real(&format!("b_{i}"))).collect();
    let mut rows: Vec<(String, Ptr)> = Vec::new();
    for i in 0..count {
        rows.push((format!("positive_{i}"), ctx.cmp(Z3_mk_ge, slopes[i], ctx.num(1))));
    }
    for s in 0..refinement {
        let source = usize::try_from(s % modulus).map_err(|_| overflow())?;
        let odd = s % 2 == 1;
        let first = if odd {
            (refinement.checked_mul(3).ok_or_else(overflow)? / 2, (s.checked_mul(3).ok_or_else(overflow)? + 1) / 2)
        } else {
            (refinement / 2, s / 2)
        };
        let mut edges = vec![first, (refinement.checked_mul(2).ok_or_else(overflow)?, s.checked_mul(2).ok_or_else(overflow)?)];
        if s % 3 == 2 {
            edges.push((refinement.checked_mul(2).ok_or_else(overflow)? / 3, (s * 2 - 1) / 3));
        }
        let mut options = Vec::new();
        for (a, b) in edges {
            let target = usize::try_from(b % modulus).map_err(|_| overflow())?;
            // slope = slopes[target]*A - slopes[source]*refinement
            let left = ctx.bin(Z3_mk_mul, slopes[target], ctx.num(a));
            let right = ctx.bin(Z3_mk_mul, slopes[source], ctx.num(refinement));
            let slope = ctx.bin(Z3_mk_sub, left, right);
            // offset = slopes[target]*B + offsets[target] - slopes[source]*s - offsets[source]
            let t1 = ctx.bin(Z3_mk_mul, slopes[target], ctx.num(b));
            let t2 = ctx.bin(Z3_mk_add, t1, offsets[target]);
            let t3 = ctx.bin(Z3_mk_mul, slopes[source], ctx.num(s));
            let t4 = ctx.bin(Z3_mk_sub, t2, t3);
            let offset = ctx.bin(Z3_mk_sub, t4, offsets[source]);
            // z3.Or(slope < 0, z3.And(slope == 0, offset < 0))
            let lt = ctx.cmp(Z3_mk_lt, slope, ctx.num(0));
            let eq = ctx.cmp(Z3_mk_eq, slope, ctx.num(0));
            let olt = ctx.cmp(Z3_mk_lt, offset, ctx.num(0));
            let and = ctx.many(Z3_mk_and, &[eq, olt]);
            options.push(ctx.many(Z3_mk_or, &[lt, and]));
        }
        rows.push((format!("class_{s}"), ctx.many(Z3_mk_or, &options)));
    }

    // SAFETY: every call below gets handles of `ctx`; strings are copied at once.
    unsafe {
        // Reference counts as the Python objects leave them: the context counts references, and
        // which nodes die and when changes the node ids Z3 reuses later, hence the unsat cores.
        // Python keeps one reference each to the slopes, offsets and row conditions, and none to
        // the intermediate terms, so release the references taken while building.
        for p in slopes.iter().chain(&offsets) {
            Z3_inc_ref(ctx.0, *p);
        }
        for (_, c) in &rows {
            Z3_inc_ref(ctx.0, *c);
        }
        let built: Vec<Ptr> = ctx.1.borrow_mut().drain(..).collect();
        for p in built {
            Z3_dec_ref(ctx.0, p);
        }

        let solver = Z3_mk_solver(ctx.0);
        Z3_solver_inc_ref(ctx.0, solver);
        let params = Z3_mk_params(ctx.0);
        Z3_params_inc_ref(ctx.0, params);
        // Python passes the int to a ctypes c_uint, which wraps modulo 2**32.
        let wrapped = c_uint::try_from(timeout & 0xFFFF_FFFF).map_err(|_| overflow())?;
        Z3_params_set_uint(ctx.0, params, ctx.sym("timeout"), wrapped);
        Z3_params_set_uint(ctx.0, params, ctx.sym("random_seed"), 0);
        Z3_solver_set_params(ctx.0, solver, params);
        Z3_params_dec_ref(ctx.0, params);
        for (name, condition) in &rows {
            let tracker = ctx.boolean(name);
            Z3_solver_assert_and_track(ctx.0, solver, *condition, tracker);
            Z3_dec_ref(ctx.0, tracker);
        }
        ctx.1.borrow_mut().clear();
        let names: Vec<&str> = rows.iter().map(|(n, _)| n.as_str()).collect();
        let smt_text = format!("{}\n(check-sat-assuming ({}))\n", text(Z3_solver_to_string(ctx.0, solver)), names.join(" "));
        let smt_sha256 = Sha256::digest(smt_text.as_bytes()).iter().fold(String::new(), |mut acc, byte| {
            let _ = write!(acc, "{byte:02x}");
            acc
        });
        let started = Instant::now();
        let verdict = Z3_solver_check_assumptions(ctx.0, solver, 0, [std::ptr::null_mut::<c_void>(); 0].as_ptr());
        let seconds = started.elapsed().as_secs_f64();
        let mut case = Case {
            modulus,
            refinement,
            status: match verdict {
                L_FALSE => "unsat",
                L_TRUE => "sat",
                L_UNDEF => "unknown",
                other => return Err(format!("unexpected check result {other}")),
            },
            seconds,
            smt_sha256,
            unsat_core: None,
            coefficients: None,
            reason: None,
        };
        // Python's loop variables `condition` (last row), `a` and `b` (last pair) stay alive to
        // the end of the function.
        let last_condition = rows.last().map(|r| r.1);
        if let Some(c) = last_condition {
            Z3_inc_ref(ctx.0, c);
        }
        let mut model_handle: Option<Ptr> = None;
        match verdict {
            L_FALSE => {
                let core = Z3_solver_get_unsat_core(ctx.0, solver);
                Z3_ast_vector_inc_ref(ctx.0, core);
                let size = Z3_ast_vector_size(ctx.0, core);
                let mut out = Vec::new();
                for i in 0..size {
                    out.push(ctx.show(Z3_ast_vector_get(ctx.0, core, i))?);
                }
                Z3_ast_vector_dec_ref(ctx.0, core);
                case.unsat_core = Some(out);
            }
            L_TRUE => {
                let model = Z3_solver_get_model(ctx.0, solver);
                Z3_model_inc_ref(ctx.0, model);
                model_handle = Some(model);
                let eval = |t: Ptr, completion: bool| -> Result<String, String> {
                    let mut value: Ptr = std::ptr::null_mut();
                    if !Z3_model_eval(ctx.0, model, t, completion, &mut value) {
                        return Err("failed to evaluate expression in the model".to_string());
                    }
                    Z3_inc_ref(ctx.0, value);
                    let shown = ctx.show(value);
                    Z3_dec_ref(ctx.0, value);
                    shown
                };
                let mut out = Vec::new();
                for (a, b) in slopes.iter().zip(&offsets) {
                    let first = eval(*a, false)?;
                    let second = eval(*b, true)?;
                    out.push([first, second]);
                }
                case.coefficients = Some(out);
                if let (Some(a), Some(b)) = (slopes.last(), offsets.last()) {
                    Z3_inc_ref(ctx.0, *a);
                    Z3_inc_ref(ctx.0, *b);
                }
            }
            _ => case.reason = Some(text(Z3_solver_get_reason_unknown(ctx.0, solver))),
        }
        // The frame of `solve` is cleared from the last local variable to the first: `b`, `a`,
        // `model`, `condition`, `solver`, `rows`, `offsets`, `slopes` (a list releases its items
        // last to first). Releasing in this order reproduces the ids Z3 hands out afterwards.
        if let Some(m) = model_handle {
            if let (Some(a), Some(b)) = (slopes.last(), offsets.last()) {
                Z3_dec_ref(ctx.0, *b);
                Z3_dec_ref(ctx.0, *a);
            }
            Z3_model_dec_ref(ctx.0, m);
        }
        if let Some(c) = last_condition {
            Z3_dec_ref(ctx.0, c);
        }
        Z3_solver_dec_ref(ctx.0, solver);
        for (_, c) in rows.iter().rev() {
            Z3_dec_ref(ctx.0, *c);
        }
        for p in offsets.iter().rev() {
            Z3_dec_ref(ctx.0, *p);
        }
        for p in slopes.iter().rev() {
            Z3_dec_ref(ctx.0, *p);
        }
        Ok(case)
    }
}

/// `json.dumps` string (ensure_ascii).
fn json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (' '..='~').contains(&c) => out.push(c),
            c => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
        }
    }
    out.push('"');
    out
}

/// Python `int(token)` for a command-line value; `None` when Python would raise.
fn python_int(token: &str) -> Option<i128> {
    let t = token.trim();
    let (negative, digits) = match t.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, t.strip_prefix('+').unwrap_or(t)),
    };
    let ok = !digits.is_empty()
        && digits.chars().all(|c| c.is_ascii_digit() || c == '_')
        && !digits.starts_with('_')
        && !digits.ends_with('_')
        && !digits.contains("__");
    if !ok {
        return None;
    }
    let value: i128 = digits.replace('_', "").parse().ok()?;
    Some(if negative { -value } else { value })
}

fn usage_error(message: &str) -> ExitCode {
    eprintln!("usage: search-graph-ranks [--moduli MODULI [MODULI ...]] [--timeout-ms TIMEOUT_MS]");
    eprintln!("search-graph-ranks: error: {message}");
    ExitCode::from(2)
}

fn looks_negative_number(t: &str) -> bool {
    t.strip_prefix('-').is_some_and(|r| !r.is_empty() && r.chars().all(|c| c.is_ascii_digit() || c == '.') && r.chars().any(|c| c.is_ascii_digit()))
}

fn main() -> ExitCode {
    let mut moduli: Vec<i128> = DEFAULT_MODULI.iter().map(|m| i128::from(*m)).collect();
    let mut timeout: i128 = 30000;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        let token = &args[i];
        let (flag, inline) = match token.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v.to_string())),
            _ => (token.as_str(), None),
        };
        let resolved = if flag.starts_with("--") && flag.len() > 2 {
            let matches: Vec<&str> = ["--moduli", "--timeout-ms", "--help"].into_iter().filter(|o| o.starts_with(flag)).collect();
            let exact = matches.iter().find(|o| **o == flag).copied();
            match (exact, matches.as_slice()) {
                (Some(o), _) => Some(o),
                (None, [one]) => Some(*one),
                _ => None,
            }
        } else if flag == "-h" {
            Some("--help")
        } else {
            None
        };
        i += 1;
        match resolved {
            Some("--help") => {
                println!("usage: search-graph-ranks [-h] [--moduli MODULI [MODULI ...]] [--timeout-ms TIMEOUT_MS]");
                return ExitCode::SUCCESS;
            }
            Some("--moduli") => {
                let mut values = Vec::new();
                if let Some(v) = inline {
                    values.push(v);
                } else {
                    while i < args.len() && (!args[i].starts_with('-') || looks_negative_number(&args[i])) {
                        values.push(args[i].clone());
                        i += 1;
                    }
                }
                if values.is_empty() {
                    return usage_error("argument --moduli: expected at least one argument");
                }
                let mut parsed = Vec::new();
                for v in &values {
                    match python_int(v) {
                        Some(n) => parsed.push(n),
                        None => return usage_error(&format!("argument --moduli: invalid int value: '{v}'")),
                    }
                }
                moduli = parsed;
            }
            Some("--timeout-ms") => {
                let value = match inline {
                    Some(v) => v,
                    None if i < args.len() && (!args[i].starts_with('-') || looks_negative_number(&args[i])) => {
                        i += 1;
                        args[i - 1].clone()
                    }
                    None => return usage_error("argument --timeout-ms: expected one argument"),
                };
                match python_int(&value) {
                    Some(n) => timeout = n,
                    None => return usage_error(&format!("argument --timeout-ms: invalid int value: '{value}'")),
                }
            }
            _ => return usage_error(&format!("unrecognized arguments: {token}")),
        }
    }
    if moduli.iter().any(|m| *m <= 0) || timeout <= 0 {
        return usage_error("moduli and timeout must be positive");
    }
    let Ok(timeout) = u64::try_from(timeout) else {
        return usage_error("timeout too large for this port (more than 64 bits)");
    };
    let mut moduli_u = Vec::new();
    for m in &moduli {
        match u64::try_from(*m) {
            Ok(v) => moduli_u.push(v),
            Err(_) => return usage_error("modulus too large for this port (more than 64 bits)"),
        }
    }

    let ctx = Ctx::new();
    let mut cases = Vec::new();
    for modulus in moduli_u {
        match solve(&ctx, modulus, timeout) {
            Ok(case) => {
                eprintln!("M={modulus}: {}", case.status);
                cases.push(case);
            }
            Err(message) => {
                eprintln!("search-graph-ranks: {message}");
                return ExitCode::FAILURE;
            }
        }
    }
    let version = {
        let (mut a, mut b, mut c, mut d) = (0, 0, 0, 0);
        // SAFETY: four valid out-pointers.
        unsafe { Z3_get_version(&mut a, &mut b, &mut c, &mut d) };
        format!("{a}.{b}.{c}")
    };
    let mut out = String::new();
    out.push_str("{\n  \"solver\": \"Z3\",\n");
    let _ = writeln!(out, "  \"version\": {},", json_string(&version));
    let _ = writeln!(out, "  \"timeout_ms\": {timeout},");
    if cases.is_empty() {
        out.push_str("  \"cases\": [],\n");
    } else {
        out.push_str("  \"cases\": [\n");
        for (n, case) in cases.iter().enumerate() {
            out.push_str("    {\n");
            let _ = writeln!(out, "      \"modulus\": {},", case.modulus);
            let _ = writeln!(out, "      \"refinement\": {},", case.refinement);
            let _ = writeln!(out, "      \"status\": {},", json_string(case.status));
            let _ = writeln!(out, "      \"seconds\": {},", python_float::repr(case.seconds));
            out.push_str(&format!("      \"smt_sha256\": {}", json_string(&case.smt_sha256)));
            if let Some(core) = &case.unsat_core {
                out.push_str(",\n");
                if core.is_empty() {
                    out.push_str("      \"unsat_core\": []");
                } else {
                    out.push_str("      \"unsat_core\": [\n");
                    let items: Vec<String> = core.iter().map(|x| format!("        {}", json_string(x))).collect();
                    out.push_str(&items.join(",\n"));
                    out.push_str("\n      ]");
                }
            }
            if let Some(co) = &case.coefficients {
                out.push_str(",\n");
                if co.is_empty() {
                    out.push_str("      \"coefficients\": []");
                } else {
                    out.push_str("      \"coefficients\": [\n");
                    let items: Vec<String> = co
                        .iter()
                        .map(|[a, b]| format!("        [\n          {},\n          {}\n        ]", json_string(a), json_string(b)))
                        .collect();
                    out.push_str(&items.join(",\n"));
                    out.push_str("\n      ]");
                }
            }
            if let Some(reason) = &case.reason {
                let _ = write!(out, ",\n      \"reason\": {}", json_string(reason));
            }
            out.push_str("\n    }");
            out.push_str(if n + 1 < cases.len() { ",\n" } else { "\n" });
        }
        out.push_str("  ],\n");
    }
    let all_unsat = cases.iter().all(|c| c.status == "unsat");
    let _ = writeln!(out, "  \"all_unsat\": {all_unsat},");
    out.push_str("  \"scope\": \"Exact SMT results for the listed templates; not kernel-checked proofs.\"\n}");
    println!("{out}");
    ExitCode::SUCCESS
}
