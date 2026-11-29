//! Exact and certified finite support for docs/SURVIVOR-BINARY-CONTINUATION.md.
//!
//! Rust only; there is no Python counterpart. Everything is integer
//! arithmetic: exhaustive enumeration with machine integers, exact counts
//! with big integers, and complex fixed-point arithmetic with explicit
//! error bounds that are carried as exact integers. The JSON output contains
//! no floating-point numbers.
//!
//! `--checks-only PATH` writes the finite checks to PATH without a manifest.
//! `--quick PATH` does the same on a reduced grid, as a smoke test.
//!
//! What is certified here is finite. The asymptotic statements in the note
//! are conjectural or written. No Collatz proof.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-binary-continuation.rs";
const DOC: &str = "docs/SURVIVOR-BINARY-CONTINUATION.md";
const OUT: &str = "results/survivor-binary-continuation";

/// Extra working bits inside the sine and cosine routine.
const GUARD: u64 = 20;
/// Number of squarings of a column phase between two rigorous re-seeds.
const RESEED: u32 = 32;
/// Fixed-point bits carried beyond t/2 in the certified recursion.
const MARGIN: u64 = 160;
/// Required decay, in bits, of a class coefficient for the class to be used.
const CLASS_DECAY: i64 = 40;

/// Set by `--quick`: a reduced grid for smoke tests. Never used for the record.
static QUICK: AtomicBool = AtomicBool::new(false);

const ENUM_MAX: usize = 26;
const IDENTITY_MAX: usize = 20;
const CENSUS: [(usize, u64); 4] = [(16, 2114), (20, 27328), (24, 286581), (26, 1037374)];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sha(path: &Path) -> String {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect()
}

// ---------------------------------------------------------------------------
// Fixed-point sine and cosine with a proved error bound
// ---------------------------------------------------------------------------

/// arctan(1/x) * 2^q. Every division truncates; the total error is below
/// 2.05 * (number of terms) + 2 units, which is below 2^12 for q <= 8192.
fn atan_inv(x: u32, q: u64) -> BigInt {
    let mut p = (BigInt::one() << q) / x;
    let x2 = x * x;
    let mut sum = BigInt::zero();
    let mut j = 0u32;
    loop {
        let term = &p / (2 * j + 1);
        if term.is_zero() {
            break;
        }
        if j % 2 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
        p /= x2;
        j += 1;
    }
    sum
}

struct Trig {
    /// Working precision in bits.
    q: u64,
    /// pi * 2^q with absolute error at most 2 units.
    pi: BigInt,
}

impl Trig {
    fn new(q: u64) -> Self {
        assert!(q >= 96 && q + 32 <= 8192);
        let big = q + 32;
        // Machin: pi = 16 arctan(1/5) - 4 arctan(1/239).
        let pi_big = atan_inv(5, big) * 16 - atan_inv(239, big) * 4;
        let pi: BigInt = pi_big >> 32u32;
        // floor(pi * 2^62) = 0xC90FDAA22168C234.
        let top = (&pi >> (q - 62)).to_u64().unwrap();
        assert!(top == 0xC90F_DAA2_2168_C234 || top == 0xC90F_DAA2_2168_C235, "pi check");
        Trig { q, pi }
    }

    /// Returns integers (c, s) with |(c + i s)/2^p - exp(2 pi i x)| <= 2^-p,
    /// where x is the fractional part of y / 2^d. Requires q >= p + GUARD.
    ///
    /// Error budget in units of 2^-q: the angle is within 4 units, every
    /// Taylor term within 7, so each of cos and sin is within 7 * 1001 + 16
    /// < 2^13; after rounding to p bits each coordinate is within
    /// 1/2 + 2^-7 units of 2^-p.
    fn unit(&self, y: &BigUint, d: u64, p: u64) -> (BigInt, BigInt) {
        let q = self.q;
        assert!(q >= p + GUARD);
        // xfp = floor(x * 2^(q+2)); its top two bits give the quadrant.
        let nb = q + 2;
        let xfp: BigUint = if d >= nb {
            (y >> (d - nb)) & ((BigUint::one() << nb) - 1u32)
        } else {
            (y & ((BigUint::one() << d) - 1u32)) << (nb - d)
        };
        let quadrant = (&xfp >> q).to_u32().unwrap();
        let r: BigUint = &xfp & ((BigUint::one() << q) - 1u32);
        let half = BigUint::one() << (q - 1);
        let mirrored = r > half;
        let r_eff: BigUint = if mirrored { (BigUint::one() << q) - &r } else { r };
        // theta = (pi/2) * r_eff, at most pi/4.
        let theta: BigInt = (&self.pi * BigInt::from(r_eff)) >> (q + 1);
        let mut term: BigInt = BigInt::one() << q;
        let mut cos = BigInt::zero();
        let mut sin = BigInt::zero();
        let mut n = 0u32;
        loop {
            match n % 4 {
                0 => cos += &term,
                1 => sin += &term,
                2 => cos -= &term,
                _ => sin -= &term,
            }
            n += 1;
            term = ((&term * &theta) >> q) / n;
            if term.is_zero() {
                break;
            }
            assert!(n < 2000, "Taylor length");
        }
        let (c0, s0) = if mirrored { (sin, cos) } else { (cos, sin) };
        let (c1, s1) = match quadrant {
            0 => (c0, s0),
            1 => (-s0, c0),
            2 => (-c0, -s0),
            _ => (s0, -c0),
        };
        let sh = q - p;
        let rnd = BigInt::one() << (sh - 1);
        let c: BigInt = (c1 + &rnd) >> sh;
        let s: BigInt = (s1 + &rnd) >> sh;
        let norm = &c * &c + &s * &s - (BigInt::one() << (2 * p));
        assert!(norm.abs() <= (BigInt::one() << (p + 2)), "unit modulus check");
        (c, s)
    }
}

// ---------------------------------------------------------------------------
// The certified (time, odd-count) recursion
// ---------------------------------------------------------------------------

struct Col {
    y: BigUint,
    c: BigInt,
    s: BigInt,
    e: u64,
    age: u32,
}

struct RunOut {
    re: BigInt,
    im: BigInt,
    err: BigUint,
    count: BigUint,
    cells: u64,
    p: u64,
    /// For every odd count k that is alive at the end: (k, e, count) with
    /// |Psi_t(k)| < 2^e * count.
    per_k: Vec<(usize, i64, BigUint)>,
}

/// Inverse of 3 modulo 2^m.
fn inv3_mod(m: u64) -> BigUint {
    let x = if m % 2 == 0 { ((BigUint::one() << (m + 1)) + 1u32) / 3u32 } else { ((BigUint::one() << m) + 1u32) / 3u32 };
    x & ((BigUint::one() << m) - 1u32)
}

/// Computes F = sum over coefficient survivors w of length t of
/// exp(2 pi i h N_{w 0^l} / 2^(t+l)) in fixed point with p fractional bits.
///
/// Psi_s(k) = [3^k > 2^s] (Psi_{s-1}(k) + omega_s(k) Psi_{s-1}(k-1)),
/// omega_s(k) = exp(-2 pi i (h 3^-k mod 2^D) / 2^D), D = t + l - s + 1.
///
/// The returned err is an exact integer bound, in units of 2^-p, for the
/// modulus of (computed - true).
fn run(t: usize, h: u64, l: usize, p: u64) -> RunOut {
    assert!(t >= 1 && l >= 1);
    let trig = Trig::new(p + GUARD);
    let tt = t + l;
    let mbits = (tt + 2) as u64;
    let mask = (BigUint::one() << mbits) - 1u32;
    let inv3 = inv3_mod(mbits);
    // blen[k] = bit length of 3^k, so 3^k > 2^s exactly when blen[k] > s.
    let mut blen = Vec::with_capacity(t + 2);
    let mut p3 = BigUint::one();
    for _ in 0..=t + 1 {
        blen.push(p3.bits() as usize);
        p3 *= 3u32;
    }
    let mut re = vec![BigInt::zero(); t + 2];
    let mut im = vec![BigInt::zero(); t + 2];
    let mut z = vec![BigUint::zero(); t + 2];
    let mut err = vec![BigUint::zero(); t + 2];
    let mut cols: Vec<Option<Col>> = (0..t + 2).map(|_| None).collect();
    re[0] = BigInt::one() << p;
    z[0] = BigUint::one();
    let mut ycur = BigUint::from(h) & &mask;
    let mut lo_prev = 0usize;
    let mut kmin = 0usize;
    let mut cells = 0u64;
    for s in 1..=t {
        let d = (tt - s + 1) as u64;
        ycur = (&ycur * &inv3) & &mask;
        cols[s] = Some(Col { y: ycur.clone(), c: BigInt::zero(), s: BigInt::zero(), e: 0, age: RESEED });
        while blen[kmin] <= s {
            kmin += 1;
        }
        for k in (kmin..=s).rev() {
            if k == 0 || k - 1 < lo_prev {
                continue;
            }
            let col = cols[k].as_mut().unwrap();
            if col.age >= RESEED {
                let (c, sn) = trig.unit(&col.y, d, p);
                col.c = c;
                col.s = -sn;
                col.e = 1;
                col.age = 0;
            } else {
                let c2: BigInt = (&col.c * &col.c - &col.s * &col.s) >> p;
                let s2: BigInt = (&col.c * &col.s) >> (p - 1);
                col.c = c2;
                col.s = s2;
                col.e = 2 * col.e + 3;
                col.age += 1;
            }
            let pr: BigInt = (&col.c * &re[k - 1] - &col.s * &im[k - 1]) >> p;
            let pi: BigInt = (&col.c * &im[k - 1] + &col.s * &re[k - 1]) >> p;
            let add_err: BigUint = &err[k - 1] + (&z[k - 1] + (&err[k - 1] >> p) + 1u32) * col.e + 2u32;
            let zsrc = z[k - 1].clone();
            re[k] += pr;
            im[k] += pi;
            err[k] += add_err;
            z[k] += zsrc;
            cells += 1;
        }
        for k in lo_prev..kmin {
            re[k] = BigInt::zero();
            im[k] = BigInt::zero();
            z[k] = BigUint::zero();
            err[k] = BigUint::zero();
            cols[k] = None;
        }
        lo_prev = kmin;
    }
    let mut out =
        RunOut { re: BigInt::zero(), im: BigInt::zero(), err: BigUint::zero(), count: BigUint::zero(), cells, p, per_k: Vec::new() };
    for k in lo_prev..=t {
        out.re += &re[k];
        out.im += &im[k];
        out.err += &err[k];
        out.count += &z[k];
        if !z[k].is_zero() {
            // |Psi| <= |re| + |im| + err < 2^bits, and count >= 2^(bits(count) - 1).
            let x = re[k].magnitude() + im[k].magnitude() + &err[k];
            let e = x.bits() as i64 - p as i64 - z[k].bits() as i64 + 1;
            out.per_k.push((k, e, z[k].clone()));
        }
    }
    out
}

/// floor(16 log2 x) and that value plus one, for x > 0.
fn log2x16(x: &BigUint) -> (i64, i64) {
    assert!(!x.is_zero());
    let b = x.pow(16).bits() as i64;
    (b - 1, b)
}

struct Bounds {
    log2_count_x16: i64,
    lower_x16: Option<i64>,
    upper_x16: i64,
}

/// Certified bounds for 16 log2 |F| / count.
fn bounds(o: &RunOut) -> Bounds {
    let mag2 = (&o.re * &o.re + &o.im * &o.im).to_biguint().unwrap();
    let rootf = mag2.sqrt();
    let upper = &rootf + 1u32 + &o.err;
    let (c_lo, c_hi) = log2x16(&o.count);
    let p16 = 16 * o.p as i64;
    let upper_x16 = log2x16(&upper).1 - p16 - c_lo;
    let lower_x16 = if rootf > o.err { Some(log2x16(&(&rootf - &o.err)).0 - p16 - c_hi) } else { None };
    Bounds { log2_count_x16: c_lo, lower_x16, upper_x16 }
}

// ---------------------------------------------------------------------------
// Exhaustive enumeration and exact identities
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Surv {
    n: u64,
    v: u64,
    k: u8,
}

fn shortcut(x: u128) -> u128 {
    if x & 1 == 1 { (3 * x + 1) / 2 } else { x / 2 }
}

/// x~_w = -sum_i 2^tau_i 3^-(i+1) modulo 2^bits, from the odd positions.
fn two_adic_start(taus: &[u32], bits: u32) -> u64 {
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let inv3 = 0xAAAA_AAAA_AAAA_AAABu64;
    let mut acc = 0u64;
    let mut ip = 1u64;
    for &tau in taus {
        ip = ip.wrapping_mul(inv3);
        acc = acc.wrapping_add(ip.wrapping_shl(tau));
    }
    acc.wrapping_neg() & mask
}

fn odd_positions(n: u64, t: usize) -> (Vec<u32>, u128) {
    let mut x = n as u128;
    let mut taus = Vec::new();
    for i in 0..t {
        if x & 1 == 1 {
            taus.push(i as u32);
        }
        x = shortcut(x);
    }
    (taus, x)
}

fn check_enumeration() -> (Value, Vec<(usize, Vec<Surv>)>) {
    let mut pow3 = [1u64; 41];
    for i in 1..41 {
        pow3[i] = pow3[i - 1] * 3;
    }
    // Exact survivor counts from the lattice recursion.
    let mut zc = vec![0u64; ENUM_MAX + 2];
    zc[0] = 1;
    let mut lattice = vec![1u64];
    for s in 1..=ENUM_MAX {
        for k in (0..=s).rev() {
            let alive = (pow3[k] as u128) > (1u128 << s);
            let v = if alive { zc[k] + if k > 0 { zc[k - 1] } else { 0 } } else { 0 };
            zc[k] = v;
        }
        lattice.push(zc.iter().sum());
    }
    let mut cur = vec![Surv { n: 0, v: 0, k: 0 }];
    let mut rows = Vec::new();
    let mut kept: Vec<(usize, Vec<Surv>)> = Vec::new();
    let mut words = 0u64;
    let mut congruences = 0u64;
    let mut iterations = 0u64;
    let mut block_checks = 0u64;
    let mut splits = 0u64;
    let mut block_of: BTreeMap<(usize, u8, u64), u64> = BTreeMap::new();
    let mut index_of: BTreeMap<(usize, u8, u64), u64> = BTreeMap::new();
    for t in 1..=ENUM_MAX {
        let i = t - 1;
        let mut next = Vec::with_capacity(cur.len() * 2);
        for w in &cur {
            for lift in 0..2u64 {
                let vv = w.v + lift * pow3[w.k as usize];
                let (v2, k2) = if vv & 1 == 1 { ((3 * vv + 1) / 2, w.k + 1) } else { (vv / 2, w.k) };
                if (pow3[k2 as usize] as u128) > (1u128 << t) {
                    next.push(Surv { n: w.n + (lift << i), v: v2, k: k2 });
                }
            }
        }
        cur = next;
        assert_eq!(cur.len() as u64, lattice[t], "lattice count at {t}");
        let odd = cur.iter().filter(|w| w.v & 1 == 1).count() as u64;
        let mut block = [0u64; 16];
        for w in &cur {
            block[(w.v & 15) as usize] += 1;
        }
        rows.push(json!({"t": t, "survivors": cur.len(), "odd_image": odd,
            "image_mod_16_min": block.iter().min().unwrap(), "image_mod_16_max": block.iter().max().unwrap()}));
        if t <= IDENTITY_MAX {
            for w in &cur {
                let (taus, image) = odd_positions(w.n, t);
                assert_eq!(image, w.v as u128);
                assert_eq!(taus.len(), w.k as usize);
                // Coefficient survival restated on the odd positions.
                for (m, &tau) in taus.iter().enumerate() {
                    assert!(m == 0 && tau == 0 || (pow3[m] as u128) > (1u128 << tau));
                }
                words += 1;
                // X_{w'u} = X_{w'} + 2^t' 3^-k' X_u for every split w = w'u.
                let full = two_adic_start(&taus, (t + 1) as u32);
                let mask = (1u64 << (t + 1)) - 1;
                for tp in 1..t {
                    let kp = taus.iter().filter(|&&x| (x as usize) < tp).count();
                    let suffix: Vec<u32> = taus[kp..].iter().map(|&x| x - tp as u32).collect();
                    let xp = two_adic_start(&taus[..kp], (t + 1) as u32);
                    let xs = two_adic_start(&suffix, (t + 1) as u32);
                    let mut inv = 1u64;
                    for _ in 0..kp {
                        inv = inv.wrapping_mul(0xAAAA_AAAA_AAAA_AAAB);
                    }
                    let rhs = xp.wrapping_add(xs.wrapping_mul(inv) << tp) & mask;
                    assert_eq!(full, rhs, "split identity");
                    splits += 1;
                }
                for l in 1..=4usize {
                    let bits = (t + l) as u32;
                    let x = two_adic_start(&taus, bits);
                    assert_eq!(x & ((1u64 << t) - 1), w.n, "low bits");
                    let j = x >> t;
                    // T^t(N + j 2^t) = v + j 3^k, and the next l steps are even.
                    let img = w.v as u128 + j as u128 * pow3[w.k as usize] as u128;
                    assert_eq!(img & ((1u128 << l) - 1), 0, "continuation congruence");
                    congruences += 1;
                    let mut y = x as u128;
                    for step in 0..t + l {
                        let parity = (y & 1) as u32;
                        let expected = if step < t { taus.binary_search(&(step as u32)).is_ok() as u32 } else { 0 };
                        assert_eq!(parity, expected, "parity word");
                        y = shortcut(y);
                    }
                    iterations += 1;
                    if l == 1 {
                        assert_eq!(j, w.v & 1, "top bit is the image parity");
                    }
                    // The next l parities, as a function of (k, lift index j).
                    let mut u = 0u64;
                    let mut img = w.v as u128;
                    for step in 0..l {
                        u |= ((img & 1) as u64) << step;
                        img = shortcut(img);
                    }
                    if let Some(prev) = block_of.insert((l, w.k, j), u) {
                        assert_eq!(prev, u, "block is a function of the lift index");
                    }
                    if let Some(prev) = index_of.insert((l, w.k, u), j) {
                        assert_eq!(prev, j, "lift index is a function of the block");
                    }
                    block_checks += 1;
                }
            }
            block_of.clear();
            index_of.clear();
        }
        if t == 10 || t == 14 {
            kept.push((t, cur.clone()));
        }
    }
    for (t, c) in CENSUS {
        assert_eq!(lattice[t], c, "census {t}");
    }
    let v = json!({"max_length": ENUM_MAX, "rows": rows, "lattice_counts_match": ENUM_MAX,
        "census_lengths": CENSUS.iter().map(|x| x.0).collect::<Vec<_>>(),
        "identity_max_length": IDENTITY_MAX, "identity_words": words,
        "continuation_congruences": congruences, "parity_word_replays": iterations,
        "block_index_bijection_checks": block_checks, "split_identity_checks": splits});
    (v, kept)
}

/// Compares the recursion with a direct sum over enumerated survivors.
fn check_recursion_against_enumeration(kept: &[(usize, Vec<Surv>)]) -> Value {
    let p = 128u64;
    let trig = Trig::new(p + GUARD);
    let mut cases = 0u64;
    let mut lengths = Vec::new();
    for (t, level) in kept {
        let t = *t;
        lengths.push(t);
        for l in 1..=3usize {
            for h in [1u64, 2, 3, 5, 6, 7] {
                let mut bre = BigInt::zero();
                let mut bim = BigInt::zero();
                for w in level {
                    let (taus, _) = odd_positions(w.n, t);
                    let x = two_adic_start(&taus, (t + l) as u32);
                    let y = BigUint::from(h) * BigUint::from(x);
                    let (c, s) = trig.unit(&y, (t + l) as u64, p);
                    bre += c;
                    bim += s;
                }
                let o = run(t, h, l, p);
                assert_eq!(o.count, BigUint::from(level.len()));
                let dre = &o.re - &bre;
                let dim = &o.im - &bim;
                let tol = BigInt::from(o.err.clone()) + BigInt::from(level.len() as u64) + 2;
                assert!(&dre * &dre + &dim * &dim <= &tol * &tol, "recursion vs enumeration t={t} l={l} h={h}");
                cases += 1;
            }
        }
    }
    json!({"cases": cases, "lengths": lengths, "fractional_bits": p})
}

// ---------------------------------------------------------------------------
// The binary digit field of h 3^-n
// ---------------------------------------------------------------------------

fn check_field() -> Value {
    let m = 640u64;
    let inv3 = inv3_mod(m);
    let mask = (BigUint::one() << m) - 1u32;
    let mut runs = 0u64;
    let mut constant = 0u64;
    let mut alternating = 0u64;
    let mut longest = 0u64;
    for h in [1u32, 5, 7, 11, 13] {
        let mut y = BigUint::from(h);
        for _n in 0..320 {
            let next = (&y * &inv3) & &mask;
            let prev = (&y * 3u32) & &mask;
            let mut a = 1u64;
            while a + 2 < m {
                let bit = y.bit(a);
                let mut b = a;
                while b + 1 < m - 2 && y.bit(b + 1) == bit {
                    b += 1;
                }
                // Maximal run [a, b] of the value `bit`, when it starts at a.
                if a >= 3 && y.bit(a - 1) != bit && b - a + 1 >= 6 && b < m - 3 {
                    runs += 1;
                    longest = longest.max(b - a + 1);
                    // Leftward: the run persists in 3Y above position a + 1.
                    for pos in a + 2..=b {
                        assert_eq!(prev.bit(pos), bit, "leftward persistence");
                    }
                    let low = &y & ((BigUint::one() << a) - 1u32);
                    let low3 = (&low % 3u32).to_u32().unwrap();
                    let two_a_mod3 = if a % 2 == 0 { 1 } else { 2 };
                    let res3 = if bit { (low3 + 3 - two_a_mod3) % 3 } else { low3 };
                    if res3 == 0 {
                        for pos in a..=b {
                            assert_eq!(next.bit(pos), bit, "constant continuation");
                        }
                        constant += 1;
                    } else {
                        for pos in a + 1..b {
                            assert_ne!(next.bit(pos), next.bit(pos + 1), "alternating continuation");
                        }
                        alternating += 1;
                    }
                }
                a = b + 1;
            }
            y = next;
        }
    }
    // 3^(2^(D-3)) = 1 + 2^(D-1) modulo 2^D, so the top bit of 3^-n flips.
    let mut flips = 0u64;
    let inv3_64 = 0xAAAA_AAAA_AAAA_AAABu64;
    for d in 4..=18u32 {
        let md = (1u64 << d) - 1;
        let period = 1u64 << (d - 3);
        let mut table = Vec::with_capacity(2 * period as usize);
        let mut x = 1u64;
        for _ in 0..2 * period {
            table.push(x & md);
            x = x.wrapping_mul(inv3_64);
        }
        for n in 0..period as usize {
            assert_eq!(table[n + period as usize], table[n] ^ (1u64 << (d - 1)));
            flips += 1;
        }
    }
    // Reciprocity: (2^-D mod 3^n) 2^D + (3^-n mod 2^D) 3^n = 1 + 2^D 3^n.
    let mut reciprocity = 0u64;
    let mut pow3 = 1u128;
    let mut inv3n = 1u64;
    for _n in 1..=40u32 {
        pow3 *= 3;
        inv3n = inv3n.wrapping_mul(inv3_64);
        let half = (pow3 + 1) / 2; // inverse of 2 modulo 3^n
        let mut a = 1u128; // 2^-D modulo 3^n
        for d in 1..=60u32 {
            a = a * half % pow3;
            let b = (inv3n & ((1u64 << d) - 1)) as u128;
            assert_eq!(a * (1u128 << d) + b * pow3, 1 + (1u128 << d) * pow3, "reciprocity");
            reciprocity += 1;
        }
    }
    json!({"modulus_bits": m, "columns_per_multiplier": 320, "multipliers": [1, 5, 7, 11, 13], "reciprocity_checks": reciprocity,
        "runs_of_length_at_least_6": runs, "constant_continuations": constant,
        "alternating_continuations": alternating, "longest_run": longest, "top_bit_flip_checks": flips})
}

// ---------------------------------------------------------------------------
// Counting tools and explicit bounds for the average over lengths
// ---------------------------------------------------------------------------

fn check_average_tools() -> Value {
    const SMAX: usize = 420;
    const CHECK: usize = 300;
    let mut blen = Vec::with_capacity(SMAX + 2);
    let mut p3 = BigUint::one();
    for _ in 0..=SMAX + 1 {
        blen.push(p3.bits() as usize);
        p3 *= 3u32;
    }
    let mut z = vec![BigUint::zero(); SMAX + 2];
    z[0] = BigUint::one();
    let mut totals = vec![BigUint::one()];
    let mut row = vec![BigUint::one()];
    let mut cycle = 0u64;
    for s in 1..=SMAX {
        for k in (0..=s).rev() {
            let v = if blen[k] > s { if k > 0 { &z[k] + &z[k - 1] } else { z[k].clone() } } else { BigUint::zero() };
            z[k] = v;
        }
        let mut next = vec![BigUint::one(); s + 1];
        for k in 1..s {
            next[k] = &row[k - 1] + &row[k];
        }
        row = next;
        if s <= CHECK {
            // Cycle lemma: every rotation class of a word with 3^k > 2^s contains a survivor.
            for k in 0..=s {
                if blen[k] > s {
                    assert!(&z[k] * BigUint::from(s) >= row[k], "cycle lemma {s} {k}");
                    cycle += 1;
                }
            }
        }
        totals.push(z.iter().fold(BigUint::zero(), |a, b| a + b));
    }
    // Concatenation: #G_t >= #G_(t-r) #G_r.
    let mut concat = 0u64;
    for t in 2..=CHECK {
        for r in 1..t {
            assert!(totals[t] >= &totals[t - r] * &totals[r], "concatenation {t} {r}");
            concat += 1;
        }
    }
    // The order of 3 modulo 2^n is 2^(n-2).
    let mut orders = 0u64;
    for n in 4..=60u32 {
        let m = 1u128 << n;
        let mut x = 3u128;
        for _ in 0..n - 3 {
            x = x * x % m;
        }
        assert_ne!(x, 1);
        assert_eq!(x * x % m, 1);
        orders += 1;
    }
    // Explicit evaluation of the bounds of Theorem 10 and Corollary 11 at T = 2^j.
    let mut rows = Vec::new();
    for j in [60usize, 100, 200, 400] {
        let ell = j + 2;
        let jj = (41 * j + 9) / 10 + 8; // ceil(4.1 j) + 8
        let family = ell * (ell + 3) / 2 + 1;
        let c1 = BigUint::from(16u64 * (jj as u64 + 1) * family as u64);
        // First term of M_T is c1 / #G_ell < 2^-first.
        let first = totals[ell].bits() as i64 - 1 - c1.bits() as i64;
        assert!(first >= 2);
        // M_T < 2^-first + 2^-j <= 2^-(min(first, j) - 1).
        let mexp = first.min(j as i64) - 1;
        let r = j / 2 - 1;
        // 12 / #G_r^2 < 2^-(2 bits(#G_r) - 6).
        let a2 = 2 * totals[r].bits() as i64 - 6;
        // 2 (1 + ln T)^2 M_T <= 2 (1 + j)^2 M_T < 2^-(mexp - 1 - 2 ceil(log2(1 + j))).
        let lg = (usize::BITS - j.leading_zeros()) as i64; // 2^lg > j, so 2^lg >= 1 + j
        let b2 = mexp - 1 - 2 * lg;
        let c2 = 2 * j as i64;
        // The three terms sum to less than 3 * 2^-min < 2^-(min - 2).
        let pexp = a2.min(b2).min(c2) - 2;
        assert!(pexp >= 1);
        rows.push(json!({"log2_T": j, "suffix_length": ell, "class_window_J": jj, "admissible_family_bound": family,
            "survivors_at_suffix_length_bit_length": totals[ell].bits(),
            "mean_square_coefficient_below_two_to_minus": mexp,
            "r": r, "survivors_at_r_bit_length": totals[r].bits(),
            "mean_square_parity_bias_below_two_to_minus": pexp}));
    }
    json!({"cycle_lemma_checks": cycle, "concatenation_checks": concat, "order_of_three_checks": orders,
        "checked_through_length": CHECK, "explicit_bounds": rows})
}

// ---------------------------------------------------------------------------
// The splitting inequality in exact rational arithmetic
// ---------------------------------------------------------------------------

/// Exact evaluation of the right side of the splitting inequality with the
/// two-point gain 2 - sqrt 2 replaced by the smaller rational 58/100.
///
/// Returns (bound, count), both multiplied by the same power of 100, where
/// count is the number of survivors and
///   |F_t(h; l)| <= sum_w prod_{i odd} (|J_i| - (58/100) m_i) = bound.
/// Here J_i is the interval of depths open to the odd-indexed site i between
/// its even-indexed neighbours, and m_i is a number of disjoint pairs
/// {D, D+1} inside J_i at which bit D and bit D-1 of h 3^-(i+1) differ.
fn split_bound(t: usize, h: u64, l: usize) -> (BigUint, BigUint) {
    let tt = t + l;
    let mbits = (tt + 3) as u64;
    let mask = (BigUint::one() << mbits) - 1u32;
    let inv3 = inv3_mod(mbits);
    let mut blen = Vec::with_capacity(t + 2);
    let mut p3 = BigUint::one();
    for _ in 0..=t + 1 {
        blen.push(p3.bits() as usize);
        p3 *= 3u32;
    }
    // cap[i] = largest tau with 2^tau < 3^i, for i >= 1.
    let cap = |i: usize| blen[i] - 1;
    let emax = t / 2 + 1;
    let mut pow100 = vec![BigUint::one()];
    for j in 1..=emax {
        let next = &pow100[j - 1] * 100u32;
        pow100.push(next);
    }
    let mut vb = vec![BigUint::zero(); tt + 2];
    let mut vc = vec![BigUint::zero(); tt + 2];
    vb[tt] = BigUint::one();
    vc[tt] = BigUint::one();
    let mut dmax = tt;
    let mut total_b = BigUint::zero();
    let mut total_c = BigUint::zero();
    let mut y = BigUint::from(h) & &mask; // h 3^-0
    let mut ie = 0usize; // index of the current even site
    loop {
        // The word ends at the even site ie: it has ie + 1 odd steps.
        if blen[ie + 1] > t {
            let scale = &pow100[emax - ie / 2];
            for d in l + 1..=dmax {
                if !vc[d].is_zero() {
                    total_b += &vb[d] * scale;
                    total_c += &vc[d] * scale;
                }
            }
        }
        let i = ie + 1;
        if i > t - 1 {
            break;
        }
        // Column of the odd site i is h 3^-(i+1); advance y from 3^-ie.
        y = (&y * &inv3) & &mask;
        let col_even = y.clone(); // h 3^-(ie+1), unused except to advance
        let _ = col_even;
        y = (&y * &inv3) & &mask; // h 3^-(i+1)
        let digits: Vec<bool> = (0..=tt as u64 + 1).map(|pos| y.bit(pos)).collect();
        let run_start = |x: usize| digits[x] != digits[x - 1];
        let lo_i = tt.saturating_sub(cap(i));
        // The word ends at the odd site i: it has i + 1 odd steps.
        if blen[i + 1] > t {
            let scale = &pow100[emax - (ie / 2 + 1)];
            let a = lo_i.max(l + 1);
            let mut m = 0u64;
            let mut next_free = a;
            for d in a + 1..=dmax {
                let b = d - 1;
                if b >= a + 1 {
                    let x = b - 1;
                    if x >= next_free && run_start(x) {
                        m += 1;
                        next_free = x + 2;
                    }
                }
                if !vc[d].is_zero() {
                    let len = (b - a + 1) as u64;
                    total_b += &vb[d] * (100 * len - 58 * m) * scale;
                    total_c += &vc[d] * (100 * len) * scale;
                }
            }
        }
        if i + 1 > t - 1 {
            break;
        }
        let lo_e = tt.saturating_sub(cap(i + 1)).max(l + 1);
        let mut nb = vec![BigUint::zero(); tt + 2];
        let mut nc = vec![BigUint::zero(); tt + 2];
        let mut new_max = 0usize;
        if dmax >= 2 {
            for dp in lo_e..=dmax - 2 {
                let a = (dp + 1).max(lo_i);
                let mut m = 0u64;
                let mut next_free = a;
                let mut acc_b = BigUint::zero();
                let mut acc_c = BigUint::zero();
                for d in a + 1..=dmax {
                    let b = d - 1;
                    if b >= a + 1 {
                        let x = b - 1;
                        if x >= next_free && run_start(x) {
                            m += 1;
                            next_free = x + 2;
                        }
                    }
                    if !vc[d].is_zero() {
                        let len = (b - a + 1) as u64;
                        acc_b += &vb[d] * (100 * len - 58 * m);
                        acc_c += &vc[d] * (100 * len);
                    }
                }
                if !acc_c.is_zero() {
                    new_max = dp;
                    nb[dp] = acc_b;
                    nc[dp] = acc_c;
                }
            }
        }
        if new_max == 0 {
            break;
        }
        vb = nb;
        vc = nc;
        dmax = new_max;
        ie += 2;
    }
    // Remove the common scale from the count and return both on that scale.
    (total_b, total_c)
}

fn split_rows() -> Value {
    let mut tasks: Vec<(usize, u64, usize)> =
        vec![(1024, 1, 1), (1024, 3, 1), (512, 1, 1), (512, 5, 1), (512, 1, 4), (256, 1, 1), (128, 1, 1), (64, 1, 1)];
    if QUICK.load(Ordering::Relaxed) {
        tasks.retain(|x| x.0 <= 256);
    }
    let outs = parallel_map(tasks.clone(), |&(t, h, l)| {
        let (b, c) = split_bound(t, h, l);
        // The unweighted evaluation must reproduce the survivor count exactly.
        let o = run(t, 1, l, 128);
        let mut scale = BigUint::one();
        for _ in 0..t / 2 + 1 {
            scale *= 100u32;
        }
        assert_eq!(c, &o.count * &scale, "split count at {t}");
        assert!(b < c);
        // 16 log2 (b / c) < upper.
        log2x16(&b).1 - log2x16(&c).0
    });
    let mut rows: Vec<Value> = Vec::new();
    for (pos, upper) in outs.into_iter().enumerate() {
        let (t, h, l) = tasks[pos];
        rows.push(json!({"t": t, "h": h, "L": l, "log2_abs_S_x16_upper": upper}));
    }
    rows.reverse();
    json!({"rows": rows, "gain": "58/100 per disjoint white pair, a rational below 2 - sqrt 2",
        "arithmetic": "exact integers; no trigonometric evaluation"})
}

// ---------------------------------------------------------------------------
// Certified tables
// ---------------------------------------------------------------------------

fn parallel_map<T: Send + Sync, R: Send>(items: Vec<T>, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let n = items.len();
    let next = Mutex::new(0usize);
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..n).map(|_| None).collect());
    let threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1).min(n.max(1));
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let i = {
                        let mut g = next.lock().unwrap();
                        let i = *g;
                        *g += 1;
                        i
                    };
                    if i >= n {
                        break;
                    }
                    let r = f(&items[i]);
                    results.lock().unwrap()[i] = Some(r);
                }
            });
        }
    });
    results.into_inner().unwrap().into_iter().map(|x| x.unwrap()).collect()
}

fn certified_rows() -> Value {
    let mut tasks: Vec<(usize, u64, usize)> = Vec::new();
    for t in [64usize, 128, 256, 512, 1024, 2048] {
        for h in [1u64, 3, 5, 7] {
            tasks.push((t, h, 1));
        }
    }
    for (t, h, l) in [(1024usize, 1u64, 2usize), (1024, 1, 4), (1024, 1, 16), (1024, 9, 1), (1024, 27, 1), (1024, 65537, 1)] {
        tasks.push((t, h, l));
    }
    if QUICK.load(Ordering::Relaxed) {
        tasks.retain(|x| x.0 <= 512);
    }
    // Largest first, so the long runs start at once.
    let mut order: Vec<usize> = (0..tasks.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(tasks[i].0));
    let sorted: Vec<(usize, u64, usize)> = order.iter().map(|&i| tasks[i]).collect();
    let outs = parallel_map(sorted.clone(), |&(t, h, l)| {
        let p = (t as u64) / 2 + MARGIN;
        let o = run(t, h, l, p);
        let b = bounds(&o);
        (o.cells, p, o.count.bits(), b)
    });
    let mut rows: Vec<(usize, Value)> = Vec::new();
    for (pos, (cells, p, count_bits, b)) in outs.into_iter().enumerate() {
        let (t, h, l) = sorted[pos];
        let lower = b.lower_x16.expect("nonzero certified lower bound");
        assert!(b.upper_x16 - lower <= 3, "enclosure width");
        let half = 8 * t as i64;
        rows.push((order[pos], json!({"t": t, "h": h, "L": l, "fractional_bits": p, "cells": cells,
            "survivor_count_bit_length": count_bits, "log2_count_x16_floor": b.log2_count_x16,
            "log2_abs_S_x16_lower": lower, "log2_abs_S_x16_upper": b.upper_x16,
            "x16_lower_plus_half_t": lower + half, "x16_upper_plus_half_t": b.upper_x16 + half,
            "x16_upper_plus_half_log2_count": b.upper_x16 + b.log2_count_x16 / 2})));
    }
    rows.sort_by_key(|r| r.0);
    let rows: Vec<Value> = rows.into_iter().map(|r| r.1).collect();
    json!({"rows": rows, "unit": "one sixteenth of a bit", "reseed_interval": RESEED, "margin_bits": MARGIN})
}

/// Number of words u of length l such that a survivor of length t with k
/// ones, extended by u, is a survivor of length t + l.
fn admissible(t: usize, k: usize, l: usize) -> u64 {
    let mut p3 = BigUint::one();
    let mut blen = Vec::with_capacity(k + l + 1);
    for _ in 0..=k + l {
        blen.push(p3.bits() as usize);
        p3 *= 3u32;
    }
    let mut ways = vec![0u64; l + 1];
    ways[0] = 1;
    for i in 1..=l {
        for extra in (0..=i).rev() {
            let alive = blen[k + extra] > t + i;
            let v = if alive { ways[extra] + if extra > 0 { ways[extra - 1] } else { 0 } } else { 0 };
            ways[extra] = v;
        }
    }
    ways.iter().sum()
}

fn erdos_turan_rows() -> Value {
    let mut rows = Vec::new();
    let grid: Vec<(usize, usize, u64)> = if QUICK.load(Ordering::Relaxed) {
        vec![(400, 1, 63), (400, 4, 63)]
    } else {
        vec![(400, 1, 16383), (400, 4, 16383), (400, 8, 16383), (1000, 1, 4095), (1000, 4, 4095)]
    };
    for (t, l, m) in grid {
        let p = (t as u64) / 2 + MARGIN;
        let hs: Vec<u64> = (1..=m).collect();
        let outs = parallel_map(hs, |&h| {
            let o = run(t, h, l, p);
            let classes: Vec<i64> = o.per_k.iter().map(|x| x.1).collect();
            (bounds(&o).upper_x16, classes)
        });
        let base = run(t, 1, l, p);
        let n = base.per_k.len();
        let mut class_worst = vec![i64::MIN; n];
        for (_, classes) in &outs {
            assert_eq!(classes.len(), n);
            for i in 0..n {
                class_worst[i] = class_worst[i].max(classes[i]);
            }
        }
        // Pooled: |S_h| <= 2^(-decay) for every 1 <= h <= m.
        let (worst_h, worst) = outs.iter().enumerate().max_by_key(|x| x.1.0).map(|(i, u)| (i as u64 + 1, u.0)).unwrap();
        let decay = -(worst + 15).div_euclid(16);
        assert!(decay >= 40 && m < (1 << 20));
        // Classes of fixed odd count k: used when every coefficient is below 2^-CLASS_DECAY.
        let mut excluded = BigUint::zero();
        let mut used: Vec<usize> = Vec::new();
        for i in 0..n {
            if class_worst[i] <= -CLASS_DECAY {
                used.push(base.per_k[i].0);
            } else {
                excluded += &base.per_k[i].2;
            }
        }
        assert!(!used.is_empty() && !excluded.is_zero());
        assert_eq!(used[used.len() - 1] - used[0] + 1, used.len(), "used classes are consecutive");
        // excluded / count < 2^-(bits(count) - 1 - bits(excluded)).
        let excluded_bits = base.count.bits() as i64 - 1 - excluded.bits() as i64;
        assert!(excluded_bits >= 64);
        // Erdos-Turan, in the weak form D <= 6/(m+1) + 6 sum_{h<=m} |S_h| / h
        // for a point set with coefficients S_h (see the note for sources):
        // D <= 6/(m+1) + 6 * 16 * max|S_h| < 6/(m+1) + 2^7 max|S_h|,
        // since 1 + ln m < 16 for m < 2^20.
        //
        // Survival for l further steps. A word with k ones at time t has
        // adm(k) admissible continuations, and sum_k count_k adm(k) is the
        // number of survivors of length t + l.
        let next = run(t + l, 1, 1, 128).count;
        let mut check = BigUint::zero();
        for (k, _, zk) in &base.per_k {
            check += zk * admissible(t, *k, l);
        }
        assert_eq!(check, next, "continuation count identity");
        // |M 2^l / next - 1| <= 2^l (6/(m+1) + 2^-(CLASS_DECAY-7)) + 2^l excluded / next.
        let tail_bits = next.bits() as i64 - 1 - excluded.bits() as i64 - l as i64;
        assert!(tail_bits >= 64);
        let ppm = ((&next * 1_000_000u32) >> l) / &base.count;
        rows.push(json!({"t": t, "L": l, "frequencies": m, "worst_frequency": worst_h,
            "every_abs_S_at_most_two_to_minus": decay,
            "pooled_discrepancy_bound": format!("6/{} + 2^-{}", m + 1, decay - 7),
            "class_decay_bits": CLASS_DECAY, "used_odd_counts": [used[0], used[used.len() - 1]],
            "excluded_mass_below_two_to_minus": excluded_bits,
            "block_probability_error_bound": format!("6/{} + 2^-{} + 2^-{}", m + 1, CLASS_DECAY - 7, excluded_bits),
            "survivors_bit_length": base.count.bits(), "survivors_at_t_plus_L_bit_length": next.bits(),
            "least_starts_surviving_L_more": {
                "main_term": "survivors(t+L) / 2^L",
                "main_term_over_survivors_ppm_floor": ppm.to_u64().unwrap(),
                "relative_error_bound": format!("{}/{} + 2^-{} + 2^-{}", 6u64 << l, m + 1, CLASS_DECAY - 7 - l as i64, tail_bits)}}));
    }
    json!({"rows": rows, "inequality": "Erdos-Turan: D <= 6/(m+1) + 6 sum_{h<=m} |S_h|/h"})
}

// ---------------------------------------------------------------------------

fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = t.as_secs() as i64;
    let micros = t.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    // Civil-from-days (Howard Hinnant).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}.{micros:06}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

fn pretty(v: &Value) -> String {
    serde_json::to_string_pretty(v).unwrap() + "\n"
}

fn self_test() {
    // exp(2 pi i / 8) = (1 + i) / sqrt 2, and doubling the angle squares the value.
    let p = 200u64;
    let trig = Trig::new(p + GUARD);
    let (c, s) = trig.unit(&BigUint::one(), 3, p);
    assert!((&c - &s).abs() <= BigInt::from(2));
    let defect: BigInt = &c * &c * 2 - (BigInt::one() << (2 * p));
    assert!(defect.abs() <= (BigInt::one() << (p + 3)));
    let y = BigUint::parse_bytes(b"123456789abcdef0fedcba9876543210f0e1d2c3b4a5968778695a4b3c2d1e0f", 16).unwrap();
    for d in [5u64, 64, 200, 255] {
        let (c1, s1) = trig.unit(&y, d, p);
        let (c2, s2) = trig.unit(&y, d - 1, p);
        let cc: BigInt = (&c1 * &c1 - &s1 * &s1) >> p;
        let ss: BigInt = (&c1 * &s1) >> (p - 1);
        assert!((cc - c2).abs() <= BigInt::from(8) && (ss - s2).abs() <= BigInt::from(8), "doubling at {d}");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    self_test();
    let (enumeration, kept) = check_enumeration();
    let recursion = check_recursion_against_enumeration(&kept);
    let field = check_field();
    let certified = certified_rows();
    let et = erdos_turan_rows();
    let split = split_rows();
    let average = check_average_tools();
    let checks = json!({"enumeration": enumeration, "recursion_against_enumeration": recursion,
        "digit_field": field, "certified_fourier": certified, "erdos_turan": et, "splitting_bound": split,
        "average_over_lengths": average});
    if args.len() == 3 && (args[1] == "--checks-only" || args[1] == "--quick") {
        std::fs::write(&args[2], pretty(&checks)).unwrap();
        return;
    }
    let root = root();
    let out = root.join(OUT);
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join("finite-checks.json"), pretty(&checks)).unwrap();
    let mut hashes = Map::new();
    for f in [DOC, SELF, &format!("{OUT}/finite-checks.json")] {
        hashes.insert(f.to_string(), Value::from(sha(&root.join(f))));
    }
    let rows = checks["certified_fourier"]["rows"].as_array().unwrap();
    let summary = json!({
        "enumerated_lengths": ENUM_MAX,
        "identity_words": checks["enumeration"]["identity_words"],
        "recursion_cases": checks["recursion_against_enumeration"]["cases"],
        "digit_runs_checked": checks["digit_field"]["runs_of_length_at_least_6"],
        "certified_rows": rows.len(),
        "largest_certified_length": rows.iter().map(|r| r["t"].as_u64().unwrap()).max().unwrap(),
        "splitting_rows": checks["splitting_bound"]["rows"].as_array().unwrap().len(),
        "erdos_turan": checks["erdos_turan"]["rows"]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": summary,
        "certified_finite_claims": [
            "Exhaustive survivor counts and image parities through length 26",
            "The two-adic start formula, the continuation congruence and the top-bit parity rule for every survivor through length 20",
            "Agreement of the (time, odd-count) recursion with direct sums at lengths 10 and 14",
            "Rigorous enclosures of the continuation Fourier coefficients listed in finite-checks.json, through length 2048",
            "The Erdos-Turan parity-bias bounds listed in finite-checks.json, given the cited inequality",
            "The run continuation rule for the binary digits of h 3^-n on the checked range",
            "Exact rational evaluations of the splitting bound listed in finite-checks.json",
            "Two-sided counts of least starts that survive L further steps at lengths 400 and 1000, given the cited inequality",
            "The split identity on every survivor through length 20, and the cycle-lemma and concatenation inequalities through length 300",
            "Exact evaluations of the bounds of Theorem 10 and Corollary 11 at the listed powers of two"],
        "written_claims": [
            "Lemmas 1 to 5 and 9, Propositions 6, 7 and 8, Theorem 10 and Corollary 11 of the note"],
        "external_dependencies": ["Erdos-Turan inequality in the form D <= 6/(m+1) + 6 sum_{h<=m} |S_h|/h, implied by Kuipers and Niederreiter, Uniform Distribution of Sequences, Chapter 2, Theorem 2.5"],
        "not_kernel_formalized": ["All of the above"],
        "not_proved": [
            "Decay of the continuation coefficients at every length; only a mean square over lengths is proved",
            "The conjectured size two to the minus half the length",
            "Any bound valid for all lengths for the number of starts below a power of two that survive beyond the binary horizon",
            "Any statement separating 3x+1 from 3x-1",
            "Exclusion of nontrivial cycles or divergent trajectories"],
        "commands": ["cargo run --release --locked --bin verify-survivor-binary-continuation"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
