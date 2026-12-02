//! Audit of a smaller-source detour beyond the return ladder's inverse budget: fresh Lean
//! builds of the twenty-nine files behind it, replays of the generic detour, the escape family
//! 8^R-5 with R = 85 mod 162, the finite negative frontier table, extended exact inverse
//! minima, every companion branch within the budget, and four convergence witnesses.
//!
//! Kernel paths, finite inverse searches and explicit witnesses keep separate scopes. It
//! reproduces the output of the Python script `verify_minimum_inverse_escape.py`.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-inverse-escape.rs";
const PRIOR: &str = "results/minimum-return-ladder/verification.json";
const NEW_SOURCE: &str = "lean/MinimumInverseEscape.lean";
const THEOREMS: [&str; 27] = [
    "odd_meeting", "three_even_detour", "pure_inverse", "detour_predecessor",
    "detour_clock", "six_power_gain", "detour_smaller", "least_detour_exclusion",
    "least_not_273_mod_729", "hit_to_initial", "family_exponent",
    "family_congruence", "family_lift", "family_source", "family_smaller",
    "family_coalescence", "family_later_inverse", "family_later_clock",
    "family_not_least", "family_growth", "shadow_actual", "truncated_companion",
    "before_escape_lower", "smaller_requires_escape", "escape_frontier",
    "finite_negative_cycles", "finite_escape_witness",
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// A JSON value whose objects keep insertion order, like a Python dict.
enum J {
    N(String),
    S(String),
    A(Vec<J>),
    B(Vec<Build>),
    O(Vec<(String, J)>),
}

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            J::N(n) => serde_json::Number::from_str(n).unwrap().serialize(serializer),
            J::S(s) => serializer.serialize_str(s),
            J::A(a) => a.serialize(serializer),
            J::B(b) => b.serialize(serializer),
            J::O(o) => {
                let mut map = serializer.serialize_map(Some(o.len()))?;
                for (k, v) in o {
                    map.serialize_entry(k, v)?;
                }
                map.end()
            }
        }
    }
}

fn n(x: impl ToString) -> J {
    J::N(x.to_string())
}
fn s(x: &str) -> J {
    J::S(x.to_string())
}
fn obj(items: Vec<(&str, J)>) -> J {
    J::O(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}
fn nums<T: ToString>(xs: &[T]) -> J {
    J::A(xs.iter().map(|x| n(x.to_string())).collect())
}

/// A `collections.Counter` whose keys appear in the order they were first used.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, key: &'static str, k: u64) {
        match self.0.iter_mut().find(|(name, _)| *name == key) {
            Some((_, v)) => *v = v.checked_add(k).expect("no overflow"),
            None => self.0.push((key, k)),
        }
    }
    fn set(&mut self, key: &'static str, k: u64) {
        match self.0.iter_mut().find(|(name, _)| *name == key) {
            Some((_, v)) => *v = k,
            None => self.0.push((key, k)),
        }
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

fn big(x: u64) -> BigUint {
    BigUint::from(x)
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn odd(x: &BigUint) -> bool {
    x.bit(0)
}

fn mod3(x: &BigUint) -> u64 {
    u64::try_from(x % 3u32).unwrap()
}

fn ordinary(start: &BigUint, t: u64) -> Vec<BigUint> {
    let mut out = vec![start.clone()];
    for _ in 0..t {
        let x = out.last().unwrap();
        let next = if odd(x) { x * 3u32 + 1u32 } else { x >> 1usize };
        out.push(next);
    }
    out
}

fn paired(start: &BigUint, t: u64) -> Vec<BigUint> {
    let t = usize::try_from(t).unwrap();
    let mut out = vec![start.clone()];
    while out.len() <= t {
        let x = out.last().unwrap().clone();
        if odd(&x) {
            let y = &x * 3u32 + 1u32;
            out.push(y.clone());
            if out.len() <= t {
                out.push(y >> 1usize);
            }
        } else {
            out.push(x >> 1usize);
        }
    }
    out
}

fn last(v: &[BigUint]) -> &BigUint {
    v.last().unwrap()
}

fn inverse_path(b: &BigUint, word: &str, counts: &mut Counts, key: &'static str) -> BigUint {
    let mut x = b.clone();
    for step in word.chars() {
        if step == 'E' {
            x *= 2u32;
        } else {
            assert!(step == 'O' && mod3(&x) == 2);
            x = (&x * 2u32 - 1u32) / 3u32;
        }
        assert!(!x.is_zero());
        counts.add(key, 1);
    }
    x
}

fn valuation3(x: &BigUint) -> (u64, BigUint) {
    assert!(!x.is_zero());
    let (mut j, mut x) = (0, x.clone());
    while mod3(&x) == 0 {
        x /= 3u32;
        j += 1;
    }
    (j, x)
}

fn hit(r: u64, i: u64) -> BigUint {
    let block = pow(9, i) * pow(8, r - i) - 5u32;
    (block * 3u32 + 1u32) / 2u32
}

/// `minimum(b, r)` of the Python, memoized like `lru_cache`.
struct Inverse(HashMap<(BigUint, u64), BigUint>);

impl Inverse {
    fn minimum(&mut self, counts: &mut Counts, b: &BigUint, r: u64) -> BigUint {
        let key = (b.clone(), r);
        if let Some(v) = self.0.get(&key) {
            return v.clone();
        }
        counts.add("minimum_inverse_states", 1);
        let result = if mod3(b) == 0 {
            b.clone()
        } else {
            let mut pure = vec![b.clone()];
            while mod3(pure.last().unwrap()) == 2 {
                let next = (pure.last().unwrap() * 2u32 - 1u32) / 3u32;
                pure.push(next);
                counts.add("minimum_odd_edges", 1);
            }
            let mut best = pure.last().unwrap().clone();
            if r > 0 {
                for x in &pure {
                    counts.add("minimum_even_edges", 1);
                    let candidate = self.minimum(counts, &(x * 2u32), r - 1);
                    best = best.min(candidate);
                }
            }
            best
        };
        self.0.insert(key, result.clone());
        result
    }
}

fn generic_replay(counts: &mut Counts) -> J {
    for j in 0..=20u64 {
        for q in 1..=512u64 {
            let z = pow(3, j) * q;
            if u64::try_from(&z % 16u32).unwrap() != 11 {
                continue;
            }
            let nn = (&z - 3u32) / 8u32;
            let p = pow(2, j) * q - 1u32;
            let b = (&nn * 3u32 + 1u32) / 2u32;
            assert!(!nn.is_zero() && odd(&nn));
            let word = format!("EEOE{}", "O".repeat(usize::try_from(j).unwrap()));
            assert!(inverse_path(&b, &word, counts, "generic_inverse_edges") == p);
            let values = ordinary(&p, 2 * j + 5);
            assert!(values == paired(&p, 2 * j + 5) && last(&values) == last(&ordinary(&nn, 2)));
            if j >= 6 {
                assert!(!p.is_zero() && p < nn);
                counts.add("generic_strict_detours", 1);
            }
            counts.add("generic_detours", 1);
            counts.add("generic_ordinary_steps", 2 * j + 7);
        }
    }
    for t in (0..=4096u64).step_by(2) {
        let nn = big(729 * t + 273);
        let q = big(8 * t + 3);
        let p = &q * 64u32 - 1u32;
        assert!(&q * 729u32 == &nn * 8u32 + 3u32 && !p.is_zero() && p < nn);
        assert!(last(&ordinary(&p, 17)) == last(&ordinary(&nn, 2)));
        counts.add("residue_class_detours", 1);
        counts.add("residue_class_ordinary_steps", 19);
    }
    obj(vec![
        ("j_interval", nums(&[0, 20])),
        ("q_interval", nums(&[1, 512])),
        ("filter", s("3^j*q = 11 mod16, giving a positive odd n=(3^j*q-3)/8")),
        ("residue_class", s("n=729*t+273 for every even t from 0 through 4096")),
        ("scope", s("Actual integer paths; no hypothetical least counterexample is numerically instantiated.")),
    ])
}

fn modpow(mut base: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1 % m;
    base %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = r * base % m;
        }
        base = base * base % m;
        e >>= 1;
    }
    r
}

fn family_replay(counts: &mut Counts) -> J {
    let residues: Vec<u64> = (0..162u64).filter(|r| modpow(8, r + 1, 729) == 37).collect();
    assert!(residues == [85] && modpow(8, 162, 729) == 1);
    counts.set("modular_period_residues", 162);
    for h in 0..=1024u64 {
        assert!(modpow(8, 162 * h + 86, 729) == 37);
        counts.add("modular_family_indices", 1);
    }
    let mut rows = Vec::new();
    for h in 0..17u64 {
        let r = 162 * h + 85;
        let nn = pow(8, r) - 5u32;
        let q = (pow(8, r + 1) - 37u32) / 729u32;
        let p = &q * 64u32 - 1u32;
        let (j, qmax) = valuation3(&(&nn * 8u32 + 3u32));
        assert!(&q * 729u32 == &nn * 8u32 + 3u32 && !p.is_zero() && p < nn);
        assert!(u64::try_from(&nn % 729u32).unwrap() == 273);
        let indices: Vec<u64> = [0, 1, 2, r / 2, r - 1].into_iter().collect::<BTreeSet<_>>().into_iter().collect();
        let forward = ordinary(&nn, 5 * r);
        assert!(forward == paired(&nn, 5 * r) && forward.iter().min().unwrap() == &nn);
        let targets: Vec<u64> = forward[..forward.len() - 1]
            .iter()
            .enumerate()
            .filter(|(_, x)| u64::try_from(*x % 27u32).unwrap() == 20)
            .map(|(t, _)| t as u64)
            .collect();
        assert!(targets == (1..r).map(|i| 5 * i + 2).collect::<Vec<_>>());
        counts.add("family_sources", 1);
        counts.add("family_ordinary_prefix_steps", 5 * r);
        counts.add("family_target_visits", r - 1);
        for &i in &indices {
            let b = hit(r, i);
            let word = format!("{}EEOE{}", "OEO".repeat(usize::try_from(i).unwrap()), "OOOOOO");
            assert!(word.matches('E').count() as u64 == i + 3 && word.matches('O').count() as u64 == 2 * i + 7);
            assert!(inverse_path(&b, &word, counts, "family_inverse_edges") == p);
            let values = ordinary(&p, 5 * i + 17);
            assert!(values == paired(&p, 5 * i + 17) && last(&values) == &b);
            assert!(b == forward[usize::try_from(5 * i + 2).unwrap()]);
            counts.add("family_attaining_paths", 1);
            counts.add("family_attaining_ordinary_steps", 5 * i + 17);
        }
        let pmax = pow(2, j) * &qmax - 1u32;
        assert!(pmax <= p && last(&ordinary(&pmax, 2 * j + 5)) == &forward[2]);
        counts.add("maximal_valuation_detours", 1);
        counts.add("maximal_valuation_ordinary_steps", 2 * j + 5);
        rows.push(obj(vec![
            ("h", n(h)),
            ("R", n(r)),
            ("source_bits", n(nn.bits())),
            ("fixed_j6_predecessor_bits", n(p.bits())),
            ("v3_8n_plus_3", n(j)),
            ("maximal_valuation_predecessor_bits", n(pmax.bits())),
            ("sampled_target_indices", nums(&indices)),
        ]));
    }
    obj(vec![
        ("complete_h_interval", nums(&[0, 16])),
        ("modular_h_interval", nums(&[0, 1024])),
        ("residues_R_mod162", nums(&residues)),
        ("rows", J::A(rows)),
        ("scope", s("Every ordinary prefix and visit is checked for listed sources; five inverse words per source are replayed. The kernel fixed-j=6 family is distinguished from the maximal-valuation predecessor.")),
    ])
}

fn negative_table(counts: &mut Counts) -> J {
    let mut rows = Vec::new();
    let mut groups: Vec<(String, Vec<u64>)> = Vec::new();
    for m in 5..47u64 {
        let mut x = m;
        let (mut e, mut o) = (0u64, 0u64);
        let mut seen = BTreeSet::new();
        let mut path = vec![m];
        while x != 7 && !seen.contains(&x) {
            seen.insert(x);
            if x % 2 == 1 {
                x = (x.checked_mul(3).expect("no overflow") - 1) / 2;
                o += 1;
            } else {
                x /= 2;
                e += 1;
            }
            path.push(x);
        }
        let outcome = if x == 7 {
            (i64::try_from(2 * e + 1).unwrap() - i64::try_from(o).unwrap()).to_string()
        } else if seen.contains(&1) {
            "cycle1".to_string()
        } else {
            "cycle17".to_string()
        };
        if outcome == "cycle17" {
            assert!(seen.contains(&17) && !seen.contains(&7));
        }
        match groups.iter_mut().find(|(k, _)| *k == outcome) {
            Some((_, v)) => v.push(m),
            None => groups.push((outcome.clone(), vec![m])),
        }
        rows.push(obj(vec![
            ("m", n(m)),
            ("first_path", nums(&path)),
            ("outcome", J::S(outcome)),
            ("even_steps", n(e)),
            ("odd_steps", n(o)),
        ]));
        counts.add("negative_table_states", 1);
        counts.add("negative_table_steps", e + o);
    }
    let expected: [&[u64]; 4] = [&[5], &[9, 10], &[18, 19, 20], &[35, 36, 38, 40]];
    let mut bounds = Vec::new();
    for f in 0..4u64 {
        let bound = 1 + u64::try_from(pow(4, 1) * pow(9, f) / pow(4, f)).expect("fits");
        let key = (2 * f).to_string();
        let group = &groups.iter().find(|(k, _)| *k == key).expect("group exists").1;
        let candidates: Vec<u64> = group.iter().copied().filter(|&m| m <= bound).collect();
        assert!(candidates == expected[usize::try_from(f).unwrap()]);
        bounds.push(obj(vec![("f", n(f)), ("m_upper_bound", n(bound)), ("candidate_m", nums(&candidates))]));
    }
    obj(vec![
        ("complete_m_interval", nums(&[5, 46])),
        ("rows", J::A(rows)),
        ("groups", J::O(groups.iter().map(|(k, v)| (k.clone(), nums(v))).collect())),
        ("frontier_candidates", J::A(bounds)),
        ("scope", s("Finite forward enumeration checks the table. Its extension to arbitrary inverse lengths uses the written cycle/count argument; the exact minimum classification is not a new kernel root.")),
    ])
}

fn extended_minima_replay(counts: &mut Counts) -> J {
    let mut minimum = Inverse(HashMap::new());
    let mut indices: Vec<u64> = (3..514).step_by(2).collect();
    indices.push(1025);
    let mut improved = Vec::new();
    for &r in &indices {
        let nn = pow(8, r) - 5u32;
        let (j, q) = valuation3(&(&nn * 8u32 + 3u32));
        let p = pow(2, j) * &q - 1u32;
        assert!(j >= 2 && (p < nn) == (j >= 6) && (j >= 6) == (r % 162 == 85));
        let targets = if r <= 17 { r } else { 7 };
        for i in 0..targets {
            let b = hit(r, i);
            for extra in 0..4u64 {
                let expected = if extra < 3 { nn.clone() } else { nn.clone().min(p.clone()) };
                assert!(minimum.minimum(counts, &b, i + extra) == expected, "{r} {i} {extra}");
                counts.add("extended_inverse_minima", 1);
                if expected < nn {
                    counts.add("extended_strict_minima", 1);
                }
            }
        }
        if p < nn {
            improved.push(obj(vec![
                ("R", n(r)),
                ("valuation", n(j)),
                ("source_bits", n(nn.bits())),
                ("minimum_bits", n(p.bits())),
            ]));
        }
        counts.add("extended_sources", 1);
        minimum.0.clear();
    }
    obj(vec![
        ("complete_odd_R_interval", nums(&[3, 513])),
        ("additional_R", nums(&[1025])),
        ("indices_for_R_through17", s("all i=0..R-1")),
        ("indices_for_larger_R", s("all i=0..6")),
        ("extra_budget_interval", nums(&[0, 3])),
        ("strict_improvement_sources", J::A(improved)),
        ("scope", s("Complete inverse optimization for each explicitly listed query; finite evidence for the written general classification, not a substitute for its proof.")),
    ])
}

fn companion_replay(counts: &mut Counts) -> J {
    let table: [&[u64]; 4] = [&[5], &[9, 10], &[18, 19, 20], &[35, 36, 38, 40]];
    let mut cases: Vec<(String, u64)> = Vec::new();
    let mut queries = Vec::new();
    let mut rs: Vec<u64> = (3..16).step_by(2).collect();
    rs.push(85);
    for r in rs {
        let targets = if r != 85 { r } else { 7 };
        for i in 0..targets {
            let nn = pow(8, r) - 5u32;
            let b = hit(r, i);
            let l = 2 * i + 1;
            let (j, qq) = valuation3(&(&nn * 8u32 + 3u32));
            let expected = nn.clone().min(pow(2, j) * &qq - 1u32);
            let mut stack: Vec<(BigUint, Option<BigUint>, u64, u64)> = vec![(b.clone(), Some(big(7)), 0, 0)];
            let mut best = b.clone();
            while let Some((x, m, e, o)) = stack.pop() {
                assert!(e <= i + 3 && x >= expected);
                best = best.min(x.clone());
                counts.add("complete_inverse_nodes", 1);
                if o <= l {
                    let mv = m.clone().expect("companion integral");
                    assert!(mv >= big(5) && mv <= pow(2, e) * 7u32 && o <= 2 * e + 1);
                    let d = 2 * e + 1 - o;
                    assert!(pow(2, d) * (&mv - 1u32) <= pow(3, d) * 4u32);
                    assert!(pow(3, o) * (&x + &mv) == pow(2, e + o) * (&b + 7u32));
                    assert!(x >= nn);
                    counts.add("truncated_companion_nodes", 1);
                    if o == l {
                        let f = i64::try_from(e).unwrap() - i64::try_from(i).unwrap();
                        assert!((0..=3).contains(&f));
                        let fu = u64::try_from(f).unwrap();
                        assert!(&x + &mv == pow(2, 3 * r + fu));
                        let mu = u64::try_from(&mv).ok();
                        assert!(mu.is_some_and(|v| table[usize::try_from(f).unwrap()].contains(&v)));
                        counts.add("frontier_nodes", 1);
                        if mod3(&x) == 2 {
                            let mu = mu.unwrap();
                            assert!([(2, 18), (3, 35), (3, 38)].contains(&(fu, mu)));
                            let key = format!("{f},{mu}");
                            match cases.iter_mut().find(|(k, _)| *k == key) {
                                Some((_, v)) => *v += 1,
                                None => cases.push((key, 1)),
                            }
                        }
                    }
                }
                if e < i + 3 {
                    stack.push((&x * 2u32, m.as_ref().map(|v| v * 2u32), e + 1, o));
                }
                if mod3(&x) == 2 {
                    let mut mm = None;
                    if o < l {
                        let t = m.as_ref().expect("companion integral") * 2u32 + 1u32;
                        assert!(mod3(&t) == 0);
                        mm = Some(t / 3u32);
                    }
                    stack.push(((&x * 2u32 - 1u32) / 3u32, mm, e, o + 1));
                }
            }
            assert!(best == expected);
            counts.add("complete_companion_queries", 1);
            queries.push(obj(vec![("R", n(r)), ("i", n(i)), ("budget", n(i + 3))]));
        }
    }
    obj(vec![
        ("queries", J::A(queries)),
        ("first_escape_cases_f_m", J::O(cases.into_iter().map(|(k, v)| (k, n(v))).collect())),
        ("scope", s("Every inverse branch through the stated budget, including after the companion ceases to be integral. No unrestricted ancestor minimum is inferred.")),
    ])
}

fn convergence_replay(counts: &mut Counts) -> J {
    let nn = pow(8, 85) - 5u32;
    let p = ((pow(8, 86) - 37u32) / 729u32) * 64u32 - 1u32;
    let mut rows = Vec::new();
    for (x, t) in [(big(7563), 83u64), (big(5311), 98), (nn, 2119), (p, 2134)] {
        let values = ordinary(&x, t);
        assert!(values == paired(&x, t) && last(&values).is_one());
        assert!(!values[..values.len() - 1].iter().any(|v| v.is_one()));
        rows.push(obj(vec![("source", J::N(x.to_string())), ("source_bits", n(x.bits())), ("first_arrival", n(t))]));
        counts.add("kernel_arrival_witnesses", 1);
        counts.add("kernel_arrival_ordinary_steps", t);
    }
    obj(vec![
        ("rows", J::A(rows)),
        ("scope", s("Arrival existence is axiom-free kernel computation. First-arrival minimality is independently checked here. No universal family convergence is claimed.")),
    ])
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

/// The `'name' depends on axioms: [..]` or `'name' does not depend on any axioms` lines
/// of the Lean output, as the regex with the multiline flag found them.
fn axiom_roots(text: &str) -> Vec<(String, String)> {
    let mut roots = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        if !line.starts_with('\'') {
            continue;
        }
        let rest = &text[start + 1..];
        let Some(end) = rest.find('\'') else { continue };
        if end == 0 {
            continue;
        }
        let name = &rest[..end];
        let Some(after) = rest[end + 1..].strip_prefix(' ') else { continue };
        if let Some(tail) = after.strip_prefix("depends on axioms:") {
            let tail = tail.trim_start();
            if let Some(list) = tail.strip_prefix('[')
                && let Some(close) = list.find(']')
            {
                roots.push((name.to_string(), list[..close].to_string()));
            }
        } else if after.starts_with("does not depend on any axioms") {
            roots.push((name.to_string(), String::new()));
        }
    }
    roots
}

/// The names in `^theorem (\w+)` matches of a source file.
fn theorem_names(text: &str) -> BTreeSet<String> {
    text.split('\n')
        .filter_map(|line| {
            let name: String = line
                .strip_prefix("theorem ")?
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            (!name.is_empty()).then_some(name)
        })
        .collect()
}

fn build_lean(root: &Path, out: &Path, directory: &Path, sources: &[String]) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|x| text.contains(x)));
        let roots = axiom_roots(&text);
        if source == NEW_SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(name, _)| name.clone()).collect();
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let theorems = theorem_names(&fs::read_to_string(root.join(source)).unwrap());
            assert!(theorems == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
            for theorem in ["finite_negative_cycles", "finite_escape_witness"] {
                assert!(text.contains(&format!("'{stem}.{theorem}' does not depend on any axioms")));
            }
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        builds.push(Build {
            source: source.clone(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap(),
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).unwrap(), now.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

/// A fresh private directory named like `tempfile.TemporaryDirectory(prefix=...)` makes one.
fn temp_directory() -> PathBuf {
    let alphabet: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789_".chars().collect();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut seed = nanos ^ (u128::from(std::process::id()) << 64);
    let mut suffix = String::new();
    for _ in 0..8 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        suffix.push(alphabet[usize::try_from(seed >> 64).unwrap() % alphabet.len()]);
    }
    let directory = env::temp_dir().join(format!("collatz-inverse-escape-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-inverse-escape");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    println!("Authenticated prior hashes: {}", hashes.len());
    let mut sources: Vec<String> = prior["builds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["source"].as_str().unwrap().to_string())
        .collect();
    sources.push(NEW_SOURCE.to_string());
    assert!(sources.len() == 29);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let mut sections: Vec<(&str, J)> = Vec::new();
    type Check = fn(&mut Counts) -> J;
    let checks: [(&str, Check); 6] = [
        ("generic_detour", generic_replay),
        ("escape_family", family_replay),
        ("negative_frontier_table", negative_table),
        ("extended_minima", extended_minima_replay),
        ("companion_branches", companion_replay),
        ("kernel_arrivals", convergence_replay),
    ];
    for (name, check) in checks {
        sections.push((name, check(&mut counts)));
        println!("Independent replay passed: {name}");
    }
    let mut replay = vec![("status", s("passed")), ("counts", counts_json(&counts))];
    replay.extend(sections);
    fs::write(out.join("replay.json"), json_text(&obj(replay))).unwrap();
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, "docs/MINIMUM-INVERSE-ESCAPE.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|x| format!("results/minimum-inverse-escape/{x}")));
    let strings = |xs: &[&str]| J::A(xs.iter().map(|x| s(x)).collect());
    let record = obj(vec![
        ("status", s("passed")),
        ("verified_at_utc", J::S(utc_now())),
        ("collatz_status", s("unresolved")),
        ("lean_version", J::S(version)),
        ("builds", J::B(builds)),
        ("kernel_theorems_audited", n(THEOREMS.len())),
        ("prior_hashes_validated", obj(vec![(PRIOR, n(hashes.len()))])),
        ("finite_replay_counts", counts_json(&counts)),
        ("kernel_scope", s("For positive q and odd n with 3^j*q=8n+3, an actual predecessor 2^j*q-1 coalesces at ordinary clocks 2j+5 and 2. It is strictly smaller for j>=6. A least counterexample cannot be 273 mod729. For R=162h+85, the source 8^R-5 has an explicit smaller predecessor at every return-ladder target b_i, using i+3 even and 2i+7 odd inverse steps. A companion exists until o=2i+1; every smaller predecessor must pass that odd-count boundary. Frontier arithmetic, actual negative companion semantics, finite negative cycles and four positive arrival witnesses are included.")),
        ("written_scope", strings(&[
            "Finite negative frontier table assembled with the cycle/count invariant for arbitrary path lengths.",
            "For odd R>=3 and 0<=i<R, exact minima at even budgets i,i+1,i+2 are 8^R-5; at i+3 the minimum is min(8^R-5,2^j*(8^(R+1)-37)/3^j-1), with j=v3(8^(R+1)-37).",
            "Strict improvement at budget i+3 occurs exactly for R=85 mod162. The complete sharpness classification is written, not a new kernel theorem.",
        ])),
        ("external_dependency", s("None. No new external theorem, finite computation, or package installation is used.")),
        ("finite_scope_limit", s("Every inverse query and complete branch traversal has explicit finite ranges. Family sources vary with the parameter. First-arrival minimality is Python, separate from kernel arrival existence.")),
        ("not_proved", strings(&[
            "Universal convergence of the return-ladder or escape subfamily.",
            "Exact minima at larger budgets, or a uniformly bounded useful inverse complexity for every least-source orbit.",
            "A universal cap/residual bound or the positive-integer Collatz conjecture.",
        ])),
        ("sha256", J::O(files.iter().map(|f| (f.clone(), J::S(digest(&root.join(f))))).collect())),
    ]);
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = obj(vec![("status", s("passed")), ("kernel_roots", n(THEOREMS.len())), ("counts", counts_json(&counts))]);
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn counts_json(c: &Counts) -> J {
    J::O(c.0.iter().map(|(k, v)| (k.to_string(), n(v))).collect())
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
