//! Exact support for the written lower-endpoint grouped-return budget: integer and rational
//! replays of the minimum continuation bounds, geometric identities, group-minimum telescoping and
//! tilted perpetuities, complete zero-gap blocks, fresh returns and grouped lower-image components,
//! after authenticating three prior records, with fresh Lean builds of thirteen files. Finite
//! checks do not settle the infinite moment or cross-component energy. It reproduces the output of
//! the Python script `verify_lower_return_energy.py`.

#[path = "../lower_return_energy.rs"]
mod lower_return_energy;
#[path = "../return_affine_budget.rs"]
mod return_affine_budget;
#[path = "../return_slope_occupation.rs"]
mod return_slope_occupation;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use lower_return_energy::{SOURCES, power};
use num_bigint::BigInt;
use num_traits::Zero;
use return_affine_budget::precision;
use return_slope_occupation::{log_precision, log2_bounds, step};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/lower-return-energy";
const SELF_PATH: &str = "src/bin/verify-lower-return-energy.rs";
const THEOREMS: [&str; 11] = [
    "lower_formal_identity", "lower_endpoint_augmented",
    "selected_even_source_injective", "selected_even_source_in_period",
    "lower_continuation_bound", "root_chord_endpoints",
    "geometric_numerator_identity", "grouped_minimum_drift",
    "grouped_minimum_budget", "lower_budget_constants", "component_energy_budget",
];
const PRIOR: [&str; 3] = [
    "results/return-affine-budget/verification.json",
    "results/return-slope-tilt/verification.json",
    "results/return-correction-moments/verification.json",
];

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, 1)
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn big(n: i128) -> BigInt {
    BigInt::from(n)
}

/// `3**e` on machine integers.
fn p3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `2**e` on machine integers.
fn sh(e: i128) -> i128 {
    1i128.checked_shl(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `4**e` on machine integers.
fn p4(e: i128) -> i128 {
    4i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `step(n)` on machine integers; all values in the enumerations are small and positive.
fn step_i(n: i128) -> i128 {
    i128::try_from(step(&BigInt::from(n))).expect("fits")
}

fn power_hi(value: &Fraction, eta: &Fraction) -> Fraction {
    power(value, eta).1
}

#[derive(Serialize)]
struct PerpetuityRow {
    eta: String,
    #[serde(rename = "H")]
    h: u32,
    partial_moment_upper: String,
    geometric_moment_upper: String,
    clipped_coefficient_upper: String,
}

fn arithmetic_and_perpetuities(counts: &mut Counter) -> Vec<PerpetuityRow> {
    assert!(128 * 128 < 2 * 91 * 91 && 3 * 128 * 128 < 2 * 157 * 157);
    assert!(91 + 157 == 248);
    for p in 0i64..8 {
        for d in 0i64..16 {
            for slow in 0i64..32 {
                for fast in 0i64..16 {
                    assert!((p + slow).min(p + d + fast) <= p + fast + slow.min(d));
                    counts.add("integer_minimum_continuation_bounds", 1);
                }
            }
        }
    }
    for r in 0u32..8 {
        for s in (r + 1)..10 {
            let mut g = BigInt::zero();
            for h in 0u32..65 {
                let rh = BigInt::from(r).pow(h);
                assert!(s * &g + &rh == r * &g + BigInt::from(s).pow(h));
                counts.add("exact_geometric_identity_checks", 1);
                g = s * &g + rh;
            }
        }
    }
    let (mut p, mut q, mut ell) = (fi(1), fi(1), fi(1));
    let (mut sp, mut sq, mut sl) = (fi(0), fi(0), fi(0));
    for h in 0u32..129 {
        assert!(fi(4) * &sp + fi(8) * &p == fi(8) + fi(49) * &sl + fi(10) * &sq);
        counts.add("finite_group_minimum_telescoping_checks", 1);
        let (np, nq, nl) = (&sp + &p, &sq + &q, &sl + &ell);
        sp = np;
        sq = nq;
        sl = nl;
        let new_p = &p / fi(2) + fr(49, 8) * &ell + fr(5, 4) * &q;
        let new_q = &q / fi(2);
        let new_ell = fr(BigInt::from(h + 2), BigInt::from(1u32) << usize::try_from(h + 1).unwrap());
        p = new_p;
        q = new_q;
        ell = new_ell;
    }
    let mut rows = Vec::new();
    for eta in [fr(1, 2), fr(3, 4), fr(7, 8), fr(15, 16)] {
        let u = fi(1) - &eta;
        let rhi = (power_hi(&fr(1, 2), &u) + power_hi(&fr(3, 2), &u)) / fi(2);
        assert!(rhi <= fi(1) - &u / fi(16) && fi(1) - &u / fi(16) < fi(1));
        let numerator_hi = power_hi(&fi(3), &u) / fi(4);
        let moment_hi = &numerator_hi / (fi(1) - &rhi);
        let clipped_hi = power_hi(&fi(2), &eta) * &moment_hi / fi(2);
        assert!(clipped_hi <= fi(6) / &u);
        counts.add("reciprocal_moment_chord_and_clipping_checks", 1);
        for h_cap in [6u32, 10] {
            // All parity words, enumerated without Collatz source iteration.
            let mut words: Vec<(BigInt, u32)> = vec![(BigInt::zero(), 0)];
            for t in 0..h_cap {
                let mut next = words.clone();
                next.extend(words.iter().map(|(n, a)| (3 * n + (BigInt::from(1u32) << usize::try_from(t).unwrap()), a + 1)));
                words = next;
            }
            let mut upper = fi(0);
            for (n, a) in &words {
                let pow3 = BigInt::from(3).pow(*a);
                upper += fr(pow3.clone(), BigInt::from(4).pow(h_cap)) * power_hi(&fr(n.clone(), pow3), &eta);
                counts.add("direct_tilted_perpetuity_words", 1);
            }
            assert!(upper <= moment_hi);
            rows.push(PerpetuityRow {
                eta: eta.to_string(),
                h: h_cap,
                partial_moment_upper: upper.to_string(),
                geometric_moment_upper: moment_hi.to_string(),
                clipped_coefficient_upper: clipped_hi.to_string(),
            });
        }
    }
    rows
}

fn zero_gap_blocks(counts: &mut Counter) {
    for v in 0i128..11 {
        for odd in [1i128, 3, 5, 17] {
            let d_gap = odd * sh(v);
            let pop = sh(v);
            let mut p_sum = 0i128;
            let mut d_sum = 0i128;
            let mut log_sum_hi = BigInt::zero();
            for r in 0..pop {
                let x0 = pop + r;
                let (mut x, mut y, mut a, mut n) = (x0, x0 + d_gap, 0i128, 0i128);
                for t in 0..v {
                    let eps = x & 1;
                    assert!(eps == y & 1);
                    n = p3(eps) * n + eps * sh(t);
                    a += eps;
                    x = step_i(x);
                    y = step_i(y);
                }
                assert!(y - x == odd * p3(a));
                p_sum += p3(a) + n;
                d_sum += y - x;
                log_sum_hi += log2_bounds(&big(y - x + 1)).1;
                counts.add("direct_zero_gap_minimum_paths", 1);
            }
            assert!(fr(big(p_sum), big(sh(v))) / fi(big(pop)) == fi(1) + fr(big(v), 4));
            assert!(d_sum == pop * d_gap);
            if v != 0 {
                assert!(log_sum_hi <= big(pop) * log2_bounds(&big(d_gap + 1)).0);
            }
            counts.add("zero_gap_mean_and_logarithmic_drift_groups", 1);
        }
    }
}

#[derive(Serialize)]
struct FreshRow {
    #[serde(rename = "D")]
    d: i64,
    #[serde(rename = "H")]
    h: i64,
    initial_lower_parity: usize,
    unfinished: i128,
    partial_clipped_correction: String,
    partial_fast_correction: String,
    partial_formal_minimum: String,
}

#[derive(Default, Clone)]
struct Cost {
    unfinished: i128,
    clip: i128,
    fast: i128,
    slope: i128,
    minimum: i128,
}

fn fresh_returns(counts: &mut Counter) -> Vec<FreshRow> {
    let mut rows = Vec::new();
    for d_gap in [1i128, 3, 5, 9, 31, 63] {
        let ell_lo = fr(log2_bounds(&big(d_gap + 1)).0, log_precision());
        for h_cap in [8i128, 12, 16] {
            let pop = sh(h_cap);
            let scale = pop * pop / 2;
            let mut costs = [Cost::default(), Cost::default()];
            for r in 0..pop {
                let x0 = pop + r;
                let (mut x, mut y) = (x0, x0 + d_gap);
                let (mut a, mut b, mut n0, mut n1) = (0i128, 0i128, 0i128, 0i128);
                let mut done = false;
                let mut t = 0i128;
                for tt in 1..=h_cap {
                    t = tt;
                    let (ep, eq) = (x & 1, y & 1);
                    let (nn0, nn1) = (p3(ep) * n0 + ep * sh(t - 1), p3(eq) * n1 + eq * sh(t - 1));
                    n0 = nn0;
                    n1 = nn1;
                    a += ep;
                    b += eq;
                    x = step_i(x);
                    y = step_i(y);
                    if a == b {
                        done = true;
                        break;
                    }
                }
                let row = &mut costs[usize::try_from(r & 1).unwrap()];
                if !done {
                    row.unfinished += 1;
                } else {
                    assert!(sh(t) * x == p3(a) * x0 + n0);
                    assert!(sh(t) * y == p3(a) * (x0 + d_gap) + n1);
                    let (slow, fast) = if r % 2 == 0 { (n0, n1) } else { (n1, n0) };
                    assert!(slow % 2 == 0);
                    let clip = slow.min(p3(a) * d_gap);
                    let multiplier = sh(h_cap - t);
                    row.clip += multiplier * clip;
                    row.fast += multiplier * fast;
                    row.slope += multiplier * p3(a);
                    row.minimum += multiplier * (p3(a) + n0).min((d_gap + 1) * p3(a) + n1);
                    assert!(fr(big(clip), big(p3(a))) == fr(big(slow), big(p3(a))).min(fi(big(d_gap))));
                    counts.add("returned_clipping_and_formal_minimum_identities", 1);
                }
                counts.add("direct_fresh_return_paths", 1);
            }
            for (parity, row) in costs.iter().enumerate() {
                assert!(fr(big(row.clip), big(scale)) <= fi(12) * &ell_lo);
                assert!(4 * row.fast <= 5 * scale);
                assert!(2 * row.slope <= scale);
                if d_gap == 1 {
                    assert!(4 * row.minimum <= (if parity == 0 { 9 } else { 7 }) * scale);
                }
                counts.add("fresh_conditional_clipping_and_fast_budgets", 1);
                rows.push(FreshRow {
                    d: i64::try_from(d_gap).unwrap(),
                    h: i64::try_from(h_cap).unwrap(),
                    initial_lower_parity: parity,
                    unfinished: row.unfinished,
                    partial_clipped_correction: fr(big(row.clip), big(scale)).to_string(),
                    partial_fast_correction: fr(big(row.fast), big(scale)).to_string(),
                    partial_formal_minimum: fr(big(row.minimum), big(scale)).to_string(),
                });
            }
            assert!(
                fr(big(costs[0].minimum + costs[1].minimum), big(2 * scale)) <= fr(7, 4) + fi(6) * &ell_lo
            );
        }
    }
    rows
}

#[derive(Serialize)]
struct ComponentRow {
    #[serde(rename = "H")]
    h: i64,
    population: i64,
    unfinished_at_cap: i64,
    selected_columns: usize,
    clock_count_components: usize,
    all_source_group_start_minimum_sum: String,
    even_grouped_minimum_cost: String,
    even_selected_endpoint_augmented_cost: String,
    individual_column_diagonal: String,
    sum_full_component_squared_norms: String,
    within_component_disjoint_source_cross: String,
    cross_component_energy: String,
    full_truncated_squared_norm: String,
}

/// The tuple `(a, min(x, y) % 3**a, P, endpoint_N, rr + e, D)` stored for a selected column.
#[derive(Clone, PartialEq)]
struct Column {
    a: i128,
    y: i128,
    p: i128,
    nn: i128,
    endpoint: i128,
    d: i128,
}

fn grouped_components(counts: &mut Counter) -> Vec<ComponentRow> {
    let mut rows = Vec::new();
    for h_cap in [8i128, 12, 16] {
        let pop = sh(h_cap);
        let scale = pop * pop;
        let mut groups: Vec<HashMap<(i128, i128, i128), i128>> = vec![HashMap::new()];
        let mut columns: HashMap<(i128, i128), Column> = HashMap::new();
        let mut unfinished = 0i128;
        for r in 0..pop {
            let x0 = pop + r;
            let (mut x, mut y) = (x0, x0 + 1);
            let (mut a, mut b, mut n0, mut n1, mut j) = (0i128, 0i128, 0i128, 0i128, 0usize);
            let mut last_d = 1i128;
            *groups[0].entry((0, 1, 1)).or_insert(0) += 1;
            let mut fused = false;
            for t in 1..=h_cap {
                let (ep, eq) = (x & 1, y & 1);
                let (nn0, nn1) = (p3(ep) * n0 + ep * sh(t - 1), p3(eq) * n1 + eq * sh(t - 1));
                n0 = nn0;
                n1 = nn1;
                a += ep;
                b += eq;
                x = step_i(x);
                y = step_i(y);
                if a != b {
                    continue;
                }
                let d = (y - x).abs();
                let p = (p3(a) + n0).min(2 * p3(a) + n1);
                assert!(sh(t) * x.min(y) + p3(a) == p3(a) * x0 + p);
                counts.add("actual_equal_count_lower_formal_identities", 1);
                if d == 0 {
                    fused = true;
                    break;
                }
                if last_d & 1 == 1 {
                    j += 1;
                    if groups.len() <= j {
                        groups.push(HashMap::new());
                    }
                    *groups[j].entry((t, d, p)).or_insert(0) += 1;
                    if r % 2 == 0 {
                        let rr = r % sh(t);
                        let e = i128::from(y < x);
                        let endpoint_n = if e == 1 { n1 } else { n0 };
                        assert!(rr + e < sh(t));
                        assert!(p3(a) + endpoint_n <= p);
                        let data = Column { a, y: x.min(y).rem_euclid(p3(a)), p, nn: endpoint_n, endpoint: rr + e, d };
                        match columns.get(&(t, rr)) {
                            Some(old) => assert!(*old == data),
                            None => {
                                columns.insert((t, rr), data);
                            }
                        }
                        counts.add("even_source_grouped_return_path_visits", 1);
                    }
                }
                last_d = d;
            }
            unfinished += i128::from(!fused);
            counts.add("direct_all_grouped_paths", 1);
        }
        let (mut ps, mut qs, mut ls) = (Vec::new(), Vec::new(), Vec::new());
        for group in &groups {
            let (mut s_p, mut s_q, mut s_l) = (BigInt::zero(), 0i128, BigInt::zero());
            for (&(t, d, p), &m) in group {
                s_p += big(m * p * sh(h_cap - t));
                s_q += m;
                s_l += big(m * pop) * log2_bounds(&big(d + 1)).0;
            }
            ps.push(s_p);
            qs.push(big(s_q * pop));
            ls.push(s_l);
        }
        let lp = log_precision();
        for j in 0..groups.len() - 1 {
            assert!(
                8 * &ps[j + 1] * &lp <= 4 * &ps[j] * &lp + 49 * &ls[j] + 10 * &qs[j] * &lp
            );
            counts.add("capped_actual_group_minimum_drift_checks", 1);
        }
        let mut components: HashMap<(i128, i128), Vec<(i128, i128, i128, i128)>> = HashMap::new();
        let mut heights: HashMap<(i128, i128), i128> = HashMap::new();
        let (mut diag, mut coefficient_cost, mut augmented_cost) = (0i128, 0i128, 0i128);
        for (&(t, _), c) in &columns {
            components.entry((t, c.a)).or_default().push((c.y, c.nn, c.endpoint, c.p));
            *heights.entry((c.a, c.y)).or_insert(0) += p3(c.a) * sh(h_cap - t);
            diag += p3(c.a) * p4(h_cap - t);
            coefficient_cost += c.p * p4(h_cap - t);
            augmented_cost += (p3(c.a) + c.nn) * p4(h_cap - t);
        }
        let mut energy = 0i128;
        for (&(t, a), items) in &components {
            let ends: BTreeSet<i128> = items.iter().map(|i| i.2).collect();
            assert!(ends.len() == items.len());
            let mut fibres: HashMap<i128, Vec<i128>> = HashMap::new();
            for &(y, nn, _, _) in items {
                fibres.entry(y).or_default().push(nn);
            }
            let mut component_energy = 0i128;
            for fibre in fibres.values() {
                let quotients: BTreeSet<i128> = fibre.iter().map(|nn| nn.div_euclid(p3(a))).collect();
                assert!(quotients.len() == fibre.len());
                let len = i128::try_from(fibre.len()).unwrap();
                assert!(len * len * p3(a) <= 2 * fibre.iter().map(|nn| p3(a) + nn).sum::<i128>());
                component_energy += p3(a) * len * len;
                counts.add("exact_lower_image_fibre_rank_checks", 1);
            }
            assert!(component_energy <= 2 * items.iter().map(|i| p3(a) + i.1).sum::<i128>());
            energy += component_energy * p4(h_cap - t);
            counts.add("entire_clock_count_component_energy_bounds", 1);
        }
        assert!(energy <= 2 * augmented_cost && 2 * augmented_cost <= 2 * coefficient_cost);
        let tail: BigInt = ps[1..].iter().sum();
        assert!(big(coefficient_cost) <= tail);
        let mut full = 0i128;
        for (&(a, y), &height) in &heights {
            let ancestors: i128 = (0..a).map(|k| heights.get(&(k, y.rem_euclid(p3(k)))).copied().unwrap_or(0)).sum();
            assert!(height % p3(a) == 0);
            full += height.div_euclid(p3(a)) * (height + 2 * ancestors);
        }
        assert!(diag <= energy && energy <= full);
        if h_cap <= 12 {
            let (mut direct, mut same) = (0i128, 0i128);
            let mut pairs = 0u64;
            for (&(t, _), c1) in &columns {
                for (&(s, _), c2) in &columns {
                    let depth = c1.a.min(c2.a);
                    if (c1.y - c2.y).rem_euclid(p3(depth)) == 0 {
                        let value = p3(depth) * sh(2 * h_cap - t - s);
                        direct += value;
                        if (t, c1.a) == (s, c2.a) {
                            same += value;
                        }
                        pairs += 1;
                    }
                }
            }
            if pairs > 0 {
                counts.add("independent_positive_lower_column_products", pairs);
            }
            assert!(direct == full && same == energy);
            counts.add("independent_full_lower_energy_decompositions", 1);
        }
        let sum_ps: BigInt = ps.iter().sum();
        let sc = big(scale);
        rows.push(ComponentRow {
            h: i64::try_from(h_cap).unwrap(),
            population: i64::try_from(pop).unwrap(),
            unfinished_at_cap: i64::try_from(unfinished).unwrap(),
            selected_columns: columns.len(),
            clock_count_components: components.len(),
            all_source_group_start_minimum_sum: fr(sum_ps, sc.clone()).to_string(),
            even_grouped_minimum_cost: fr(big(coefficient_cost), sc.clone()).to_string(),
            even_selected_endpoint_augmented_cost: fr(big(augmented_cost), sc.clone()).to_string(),
            individual_column_diagonal: fr(big(diag), sc.clone()).to_string(),
            sum_full_component_squared_norms: fr(big(energy), sc.clone()).to_string(),
            within_component_disjoint_source_cross: fr(big(energy - diag), sc.clone()).to_string(),
            cross_component_energy: fr(big(full - energy), sc.clone()).to_string(),
            full_truncated_squared_norm: fr(big(full), sc.clone()).to_string(),
        });
        println!("Exact lower-endpoint grouped components passed through clock {h_cap}");
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-lower-return-energy-")`.
fn temp_dir() -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-lower-return-energy-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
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

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: PyFloat,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_roots(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("LowerReturnEnergy.{t}")).collect();
            assert!(names == expected.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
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
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00",
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    counts: &'a Counter,
    power_precision: serde_json::Number,
    logarithm_precision: serde_json::Number,
    perpetuity_checks: &'a [PerpetuityRow],
    fresh_return_checks: &'a [FreshRow],
    grouped_component_checks: &'a [ComponentRow],
    infinite_scope: &'static str,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    floating_scope: &'static str,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 3],
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: &'a Counter,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap();
        assert!(record["status"] == "passed", "{name}");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    let perpetuities = arithmetic_and_perpetuities(&mut counts);
    zero_gap_blocks(&mut counts);
    let fresh = fresh_returns(&mut counts);
    let components = grouped_components(&mut counts);
    let replay = Replay {
        counts: &counts,
        power_precision: serde_json::Number::from(u64::try_from(precision()).unwrap()),
        logarithm_precision: serde_json::Number::from(u64::try_from(log_precision()).unwrap()),
        perpetuity_checks: &perpetuities,
        fresh_return_checks: &fresh,
        grouped_component_checks: &components,
        infinite_scope: "None. The clipped correction, grouped coefficient sum and infinite component energy remain written.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(["src/return_affine_budget.rs", "src/return_slope_occupation.rs"].map(String::from));
    files.push("docs/LOWER-RETURN-ENERGY.md".to_string());
    files.extend(PRIOR.map(String::from));
    files.push("results/lower-return-energy/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        kernel_scope: [
            "Exact smaller formal endpoint and selected endpoint coefficient.",
            "Injectivity and full-period retention of chosen endpoints of even sources.",
            "Minimum continuation, geometric sums, root comparisons and finite grouped drift arithmetic.",
        ],
        written_scope: [
            "The fresh clipped initially even correction has mean at most 12 log2(D+1).",
            "The minimum formal coefficient summed over nonfused grouped returns has mean at most 4100+36000*C_star.",
            "The sum of complete fixed-clock, fixed-count squared norms of the lower grouped-return image components is at most 8200+72000*C_star.",
        ],
        external_scope: "None. Earlier local written slope-tilt and occupation arguments are reused.",
        not_proved: [
            "A full L2 norm bound for the sum of these components.",
            "The same coefficient budget over every intervening one-step return, or the original fixed-endpoint density.",
            "A complete actual-gradient transport, Q, escape exclusion, exclusion of additional cycles, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!(
        "{}",
        json_text(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: &counts })
            .trim_end_matches('\n')
    );
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }

    #[test]
    fn constants_match_python() {
        assert_eq!(SOURCES.len(), 13);
        assert_eq!(THEOREMS.len(), 11);
        assert_eq!(precision(), BigInt::from(1u64 << 48));
    }
}
