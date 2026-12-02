//! Python's float conversions, reproduced exactly, for the programs that replace Python
//! verifiers and must write the same text: `n / d` for integers (which is also
//! `float(Fraction(n, d))`), `round(x, digits)` and `repr(x)`. The tests compare with values
//! recorded from Python 3.15.2 on 2026-12-02.

use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Serialize, Serializer};
use std::str::FromStr;

/// `mantissa * 2^exponent`, which the callers have made exactly representable.
fn compose(mantissa: u64, exponent: i64) -> f64 {
    if mantissa == 0 {
        return 0.0;
    }
    let bits = i64::from(u64::BITS - mantissa.leading_zeros());
    let leading = bits - 1 + exponent;
    assert!(leading <= 1023, "the result is too large for a float");
    if leading < -1022 {
        assert!(exponent == -1074, "a subnormal counts units of 2^-1074");
        return f64::from_bits(mantissa);
    }
    let significand = if bits <= 53 {
        mantissa << u32::try_from(53 - bits).unwrap()
    } else {
        assert!(mantissa == 1 << 53, "at most 53 significant bits");
        mantissa >> 1
    };
    f64::from_bits((u64::try_from(leading + 1023).unwrap() << 52) | (significand & ((1 << 52) - 1)))
}

/// `value >> drop`, rounded to nearest with ties to even; `sticky` says that bits below those of
/// `value` were already lost.
fn shift_round(value: &BigUint, drop: u64, sticky: bool) -> BigUint {
    if drop == 0 {
        return value.clone();
    }
    let kept = value >> drop;
    let rest = value - (&kept << drop);
    let half = BigUint::from(1u8) << (drop - 1);
    let up = rest > half || (rest == half && (sticky || kept.bit(0)));
    if up { kept + 1u8 } else { kept }
}

/// The double nearest to `n/d`, ties to even: Python's `n / d` for integers, and
/// `float(Fraction(n, d))`. Panics for `d = 0` and for a quotient beyond the largest double;
/// Python raises an exception in both cases.
pub fn quotient(n: &BigInt, d: &BigInt) -> f64 {
    assert!(!d.is_zero(), "division by zero");
    let negative = n.is_negative() != d.is_negative();
    let (a, b) = (n.magnitude(), d.magnitude());
    let magnitude = if a.is_zero() {
        0.0
    } else {
        // Scale so that the integer quotient has 55 or 56 bits.
        let scale = 55 + i64::try_from(b.bits()).unwrap() - i64::try_from(a.bits()).unwrap();
        let (top, bottom) = if scale >= 0 {
            (a << u64::try_from(scale).unwrap(), b.clone())
        } else {
            (a.clone(), b << u64::try_from(-scale).unwrap())
        };
        let (q, sticky) = (&top / &bottom, !(&top % &bottom).is_zero());
        // Keep 53 bits, or fewer where the result is subnormal.
        let drop = (i64::try_from(q.bits()).unwrap() - 53).max(scale - 1074);
        let mantissa = shift_round(&q, u64::try_from(drop).unwrap(), sticky);
        compose(mantissa.to_u64().expect("at most 54 bits"), drop - scale)
    };
    if negative { -magnitude } else { magnitude }
}

/// Python's `round(x, digits)` for a finite float: the exact value of `x` rounded to that many
/// decimals, ties to even, and then the double nearest to that decimal.
pub fn round(x: f64, digits: u32) -> f64 {
    assert!(x.is_finite(), "round of a float that is not finite");
    let bits = x.to_bits();
    let (field, fraction) = (i64::try_from((bits >> 52) & 0x7ff).unwrap(), bits & ((1 << 52) - 1));
    // |x| = mantissa * 2^exponent exactly.
    let (mantissa, exponent) = if field == 0 { (fraction, -1074) } else { (fraction | (1 << 52), field - 1075) };
    let power = BigUint::from(10u8).pow(digits);
    let scaled = BigUint::from(mantissa) * &power;
    let units = if exponent >= 0 {
        scaled << u64::try_from(exponent).unwrap()
    } else {
        shift_round(&scaled, u64::try_from(-exponent).unwrap(), false)
    };
    let magnitude = quotient(&BigInt::from(units), &BigInt::from(power));
    if x.is_sign_negative() { -magnitude } else { magnitude }
}

/// Python's `repr(x)` for a finite float: the shortest digits that read back to `x` (on a tie
/// between two such digit strings, the one that ends in an even digit), in positional form with
/// at least one digit after the point, or with an exponent (`1e-05`, `1.5e+16`) when the decimal
/// exponent is below -4 or at least 16.
pub fn repr(x: f64) -> String {
    assert!(x.is_finite(), "repr of a float that is not finite");
    let mut scientific = format!("{x:e}");
    // Rust breaks a tie between two shortest candidates upward. Its formatting to a given number
    // of digits is exact with ties to even, so prefer that string when it reads back to `x`.
    let digit_count = scientific.split_once('e').unwrap().0.chars().filter(char::is_ascii_digit).count();
    let exact = format!("{:.*e}", digit_count - 1, x);
    if exact.parse::<f64>() == Ok(x) {
        scientific = exact;
    }
    let (mantissa, exponent) = scientific.split_once('e').unwrap();
    let exponent: i32 = exponent.parse().unwrap();
    let (sign, mantissa) = match mantissa.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => ("", mantissa),
    };
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    if !(-4..16).contains(&exponent) {
        let fraction = if digits.len() > 1 { format!(".{}", &digits[1..]) } else { String::new() };
        let exponent_sign = if exponent < 0 { '-' } else { '+' };
        return format!("{sign}{}{fraction}e{exponent_sign}{:02}", &digits[..1], exponent.abs());
    }
    if exponent < 0 {
        return format!("{sign}0.{}{digits}", "0".repeat(usize::try_from(-exponent - 1).unwrap()));
    }
    let point = usize::try_from(exponent).unwrap() + 1;
    let padded = format!("{digits:0<point$}");
    let fraction = if padded.len() > point { &padded[point..] } else { "0" };
    format!("{sign}{}.{fraction}", &padded[..point])
}

unsafe extern "C" {
    #[link_name = "erf"]
    safe fn c_erf(x: f64) -> f64;
}

/// Python's `math.erf(x)`: the error function of the C library, which is what CPython calls.
/// Rust's standard library has no error function.
///
/// Like `f64::ln`, `log2`, `exp`, `powf`, `sin` and `cos`, which also go to the C library, the
/// last digit of the result can differ from one C library to another. On one machine Python and
/// Rust call the same library and agree bit for bit; the test `c_library_functions_match_python`
/// records that for this project's machine.
pub fn erf(x: f64) -> f64 {
    c_erf(x)
}

/// A float that is written to JSON as Python's `json.dumps` writes it.
pub struct PyFloat(pub f64);

impl Serialize for PyFloat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&repr(self.0)).expect("a JSON number").serialize(serializer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(n, d, bits)`: the bits of Python's `n / d`. With signs, values that round at a tie,
    /// subnormal results and the largest doubles.
    const QUOTIENTS: &[(&str, &str, u64)] = &[
        ("0", "1", 0x0000000000000000),
        ("0", "-7", 0x8000000000000000),
        ("-1", "3", 0xbfd5555555555555),
        ("1", "-3", 0xbfd5555555555555),
        ("-22", "7", 0xc009249249249249),
        ("-9007199254740993", "1", 0xc340000000000000),
        ("9007199254740993", "-1152921504606846976", 0xbf80000000000000),
        ("1", "3", 0x3fd5555555555555),
        ("2", "3", 0x3fe5555555555555),
        ("1", "10", 0x3fb999999999999a),
        ("22", "7", 0x4009249249249249),
        ("5", "2", 0x4004000000000000),
        ("1", "1024", 0x3f50000000000000),
        ("10000000000000000", "1", 0x4341c37937e08000),
        ("100000000000000000000000", "1", 0x44b52d02c7e14af6),
        ("10000000000000000000000000000000000000001", "300000000000000000000", 0x43fce97ca0f21055),
        ("7", "1000000000000000000000000000000", 0x39e1bf427f0e4a4c),
        ("9007199254740993", "1", 0x4340000000000000),
        ("9007199254740995", "1", 0x4340000000000002),
        ("18014398509481986", "1", 0x4350000000000000),
        ("18014398509481990", "1", 0x4350000000000002),
        ("1152921504606846975", "1152921504606846976", 0x3ff0000000000000),
        ("9007199254740991", "18014398509481984", 0x3fdfffffffffffff),
        ("1", "3541774862152233910272", 0x3b75555555555555),
        ("1606938044258990275541962092341162602522202993782792835301377", "1267650600228229401496703205376", 0x4630000000000000),
        ("147808829414345923316083210206383297601", "1237940039285380274899124224", 0x423bccbc7be2c629),
        ("1237940039285380274899124224", "147808829414345923316083210206383297601", 0x3da26adcc42519d5),
        ("89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608", "1", 0x7fe0000000000000),
        ("179769313486231570814527423731704356798070567525844996598917476803157260780028538760589558632766878171540458953514382464234321326889464182768467546703537516986049910576551282076245490090389328944075868508455133942304583236903222948165808559332123348274797826204144723168738177180919299881250404026184124858368", "1", 0x7fefffffffffffff),
        ("1", "44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304", 0x0010000000000000),
        ("3", "89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608", 0x0018000000000000),
        ("1", "202402253307310618352495346718917307049556649764142118356901358027430339567995346891960383701437124495187077864316811911389808737385793476867013399940738509921517424276566361364466907742093216341239767678472745068562007483424692698618103355649159556340810056512358769552333414615230502532186327508646006263307707741093494784", 0x0000000000000001),
        ("3", "404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568", 0x0000000000000002),
        ("1", "404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568", 0x0000000000000000),
        ("5", "404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568", 0x0000000000000002),
        ("4503599627370497", "404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568", 0x0008000000000000),
        ("9007199254740991", "404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568", 0x0010000000000000),
        ("1", "303603379960965927528743020078375960574334974646213177535352037041145509351993020337940575552155686742780616796475217867084713106078690215300520099911107764882276136414849542046700361613139824511859651517709117602843011225137039047927155033473739334511215084768538154328500121922845753798279491262969009394961561611640242176", 0x0000000000000001),
        ("7190298549164917", "4", 0x43198b89d6da1b75),
        ("7190298549164919", "4", 0x43198b89d6da1b77),
        ("22501", "343876", 0x3fb0c03f76977223),
        ("720213", "944549", 0x3fe86659f0519dd5),
        ("10437112062415964499", "221548969211685678", 0x40478e0b9fb988aa),
        ("7888674406291046892", "16185885877068075802", 0x3fdf313b32388a43),
        ("188557142098711185693178712891624738381897444661610165323858", "1178793818827264103431835883474592381100659886257212581", 0x410386ad8f49dc1d),
        ("529118737668424700986882316035333333299436857528553482951862", "749724913222216848950331179552831211963291975047615232", 0x412589ad039e799f),
        ("471554011970542498513788605355126302682901761915531090", "1224372326440697940062751815388470009242084354634319863776662", 0x3e99d8a4f4458da1),
        ("1427752632829485199827742243353530694002969274953866246", "339054163633171276451058651572183629872043766635253153906925", 0x3ed1a983421ccd72),
        ("222047701656701129867023059560232757", "18281740269183503122", 0x4345934dc0d0e700),
        ("462288547917590472421948448624047092", "16803371427546450671", 0x43586f6d0d523a21),
        ("14360525959510753297", "223619401201955917530422384750924387", 0x3c92827f25f1dbe7),
        ("7494628797611499050", "506659240298544460131761426635076935", 0x3c710de69bc16ed8),
    ];

    /// `(bits, text)`: a double and Python's `repr` of it. Six of them (near 1.1e15 to 2.3e15,
    /// ending in .2 or .8) are ties between two equally short digit strings.
    const REPRS: &[(u64, &str)] = &[
        (0x0000000000000000, "0.0"),
        (0x8000000000000000, "-0.0"),
        (0x3ff0000000000000, "1.0"),
        (0xbff0000000000000, "-1.0"),
        (0x3fb999999999999a, "0.1"),
        (0x3fe0000000000000, "0.5"),
        (0x4008000000000000, "3.0"),
        (0x3fd3333333333333, "0.3"),
        (0x3fe5555555555555, "0.6666666666666666"),
        (0x4059000000000000, "100.0"),
        (0x4132d68700000000, "1234567.0"),
        (0x40fe240c9fbe76c9, "123456.789"),
        (0x3ee4f8b588e368f1, "1e-05"),
        (0x3e8421f5f40d8376, "1.5e-07"),
        (0x3f1a36e2eb1c432d, "0.0001"),
        (0x3f202e4b6ce5dc68, "0.00012345"),
        (0x3f1a36371ea531a8, "9.999e-05"),
        (0x3f1a36e2eb1c432f, "0.00010000000000000003"),
        (0x430c6bf526340000, "1000000000000000.0"),
        (0x430c6bf52633ffff, "999999999999999.9"),
        (0x4341c37937e07fff, "9999999999999998.0"),
        (0x4341c37937e08000, "1e+16"),
        (0x434aa535d3d0c000, "1.5e+16"),
        (0x437b69b4ba630f35, "1.2345678901234568e+17"),
        (0x4480f0cf064dd592, "1e+22"),
        (0x44b52d02c7e14af6, "1e+23"),
        (0x442b1ae4d6e2ef50, "2.5e+20"),
        (0x54b249ad2594c37d, "1e+100"),
        (0x0000000000000001, "5e-324"),
        (0x0010000000000000, "2.2250738585072014e-308"),
        (0x7fefffffffffffff, "1.7976931348623157e+308"),
        (0x400921fb54442d18, "3.141592653589793"),
        (0xc005bf0a8b145769, "-2.718281828459045"),
        (0x3ff9c041f7ed8d33, "1.6094379124341003"),
        (0x3fe058aefa811450, "0.5108256237659905"),
        (0x3fe058aefa811450, "0.5108256237659905"),
        (0x401a6e26593cfa21, "6.607568163248772"),
        (0x4340000000000000, "9007199254740992.0"),
        (0x4330000000000000, "4503599627370496.0"),
        (0x4330000000000002, "4503599627370498.0"),
        (0x43198b89d6da1b75, "1797574637291229.2"),
        (0x43198b89d6da1b77, "1797574637291229.8"),
        (0x4310000000000005, "1125899906842625.2"),
        (0x431ffffffffffffb, "2251799813685246.8"),
        (0xc31550f7dca70001, "-1500000000000000.2"),
        (0x431550f7dca70007, "1500000000000001.8"),
        (0x32f2addc314b697d, "2.8379047992714515e-63"),
        (0x53f587887673a06f, "2.8741609274213563e+96"),
        (0x13cbc3427ab93ca2, "2.5771239179302936e-213"),
        (0x45d5ec17d9385f65, "2.713841728444778e+28"),
        (0x5f1c1146003c67f7, "1.4355594846962841e+150"),
        (0x0e477cd4b1cb37c1, "7.04486191415594e-240"),
        (0x2f1210ccdecc4483, "5.951606438356829e-82"),
        (0x4115fb42bac464fe, "360144.68238981056"),
        (0x74e274b5452dc9f4, "1.0824836875338284e+255"),
        (0x5756bc395c168caf, "5.467617619795597e+112"),
        (0x78fd353dfe09d716, "6.320297823713143e+274"),
        (0x4508595218c8d997, "3.6795030883321297e+24"),
        (0x3ec0e0723425a784, "2.011864496488779e-06"),
        (0x6acbd09072f25e0a, "2.790625070890396e+206"),
    ];

    /// `(bits, digits, bits of the result)`: Python's `round(x, digits)`.
    const ROUNDS: &[(u64, u32, u64)] = &[
        (0x3fc0000000000000, 2, 0x3fbeb851eb851eb8),
        (0x3fd8000000000000, 2, 0x3fd851eb851eb852),
        (0x4004000000000000, 0, 0x4000000000000000),
        (0x3fe0000000000000, 0, 0x0000000000000000),
        (0x3ff8000000000000, 0, 0x4000000000000000),
        (0x4005666666666666, 2, 0x40055c28f5c28f5c),
        (0x3ff0147ae147ae14, 2, 0x3ff0000000000000),
        (0x3f40624dd2f1a9fc, 3, 0x3f50624dd2f1a9fc),
        (0x405edd3c07ee0b0b, 3, 0x405edd3f7ced9168),
        (0x3e7ad7f29abcaf48, 3, 0x0000000000000000),
        (0x0000000000000001, 3, 0x0000000000000000),
        (0x3feffbe76c8b4396, 3, 0x3ff0000000000000),
        (0x3feffbe76c8b4395, 3, 0x3feff7ced916872b),
        (0x4132d687e4395810, 3, 0x4132d687e4189375),
        (0x4000000000000001, 15, 0x4000000000000000),
        (0x430c6bf526340004, 0, 0x430c6bf526340000),
        (0x4341c37937e08000, 2, 0x4341c37937e08000),
        (0x3fd3333333333334, 16, 0x3fd3333333333333),
        (0x3fd5555555555555, 5, 0x3fd555475a31a4be),
        (0x3fe5555555555555, 5, 0x3fe5555c52e72da1),
        (0x401a6e26593cfa21, 3, 0x401a6e978d4fdf3b),
        (0x3f40624dd2f1a9fb, 3, 0x0000000000000000),
        (0xbfc0000000000000, 2, 0xbfbeb851eb851eb8),
        (0xc004000000000000, 0, 0xc000000000000000),
        (0xc0934a451eb851ec, 3, 0xc0934a45a1cac083),
        (0x7e37e43c8800759c, 3, 0x7e37e43c8800759c),
        (0x3fa70a3d70a3d70a, 2, 0x3fa47ae147ae147b),
        (0x3fac28f5c28f5c29, 2, 0x3faeb851eb851eb8),
        (0x3ff0147ae147ae14, 2, 0x3ff0000000000000),
        (0x4020b0a3d70a3d71, 2, 0x4020b33333333333),
    ];

    #[test]
    fn quotient_matches_python() {
        for (n, d, want) in QUOTIENTS {
            let got = quotient(&BigInt::from_str(n).unwrap(), &BigInt::from_str(d).unwrap());
            assert_eq!(got.to_bits(), *want, "{n} / {d}");
        }
    }

    #[test]
    fn repr_matches_python() {
        for (bits, want) in REPRS {
            assert_eq!(repr(f64::from_bits(*bits)), *want, "{bits:016x}");
        }
    }

    #[test]
    fn round_matches_python() {
        for (bits, digits, want) in ROUNDS {
            assert_eq!(round(f64::from_bits(*bits), *digits).to_bits(), *want, "round({bits:016x}, {digits})");
        }
    }

    #[test]
    fn erf_has_the_exact_properties_of_the_error_function() {
        assert_eq!(erf(0.0).to_bits(), 0.0f64.to_bits());
        assert_eq!(erf(6.0), 1.0);
        for x in [0.1, 0.5, 1.0, 2.0, 3.5] {
            assert_eq!(erf(-x), -erf(x));
        }
        assert!((erf(1.0) - 0.842_700_792_949_714_9).abs() < 1e-15);
        assert!((erf(0.5) - 0.520_499_877_813_046_5).abs() < 1e-15);
    }

    /// `(bits of x, bits of f(x))` as Python 3.15.2 computed them on the machine this project is
    /// on (macOS on Apple silicon), where Python and Rust call the same C library. Elsewhere the
    /// last digit may differ, for Python as for Rust, so the comparison is made only here.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn c_library_functions_match_python() {
        const ERF: &[(u64, u64)] = &[(0x0000000000000000, 0x0000000000000000), (0x3fb999999999999a, 0x3fbcca5ea24fb334), (0x3fe0000000000000, 0x3fe0a7ef5c18edd2), (0x3ff0000000000000, 0x3feaf767a741088a), (0xbff0000000000000, 0xbfeaf767a741088a), (0x4000000000000000, 0x3fefd9ae142795e3), (0x400c000000000000, 0x3feffffe710d565e), (0xbfd5096bb98c7e28, 0xbfd6e8dbc3a95965), (0x3e112e0be826d695, 0x3e1362a9ffc610dc), (0x4018000000000000, 0x3ff0000000000000), (0x3fe6a09e667f3bcd, 0x3fe5d897a241a6fc), (0x3ff3c0ca428c59fb, 0x3fed69ea4086173e)];
        const LN: &[(u64, u64)] = &[(0x4000000000000000, 0x3fe62e42fefa39ef), (0x4008000000000000, 0x3ff193ea7aad030b), (0x4014000000000000, 0x3ff9c041f7ed8d33), (0x4024000000000000, 0x40026bb1bbb55516), (0x3fb999999999999a, 0xc0026bb1bbb55515), (0x3e112e0be826d695, 0xc034b927f32bffb8), (0x40fe240c9fbe76c9, 0x40277281cad8a844), (0x3ff0000000000001, 0x3cafffffffffffff), (0x4005bf0a8b145769, 0x3ff0000000000000), (0x7e37e43c8800759c, 0x4085963447f87fb5)];
        const LOG2: &[(u64, u64)] = &[(0x4000000000000000, 0x3ff0000000000000), (0x4008000000000000, 0x3ff95c01a39fbd68), (0x4014000000000000, 0x4002934f0979a371), (0x4024000000000000, 0x400a934f0979a371), (0x3fb999999999999a, 0xc00a934f0979a371), (0x3e112e0be826d695, 0xc03de5b8eaa8d7e0), (0x40fe240c9fbe76c9, 0x4030e9e4bf2a1cb2), (0x3ff0000000000001, 0x3cb71547652b82fd), (0x4005bf0a8b145769, 0x3ff71547652b82fe), (0x7e37e43c8800759c, 0x408f24a09f1a8b89)];
        const POWER_ONE_FIFTH: &[(u64, u64)] = &[(0x4000000000000000, 0x3ff2611186bae675), (0x4008000000000000, 0x3ff3ee8390d43956), (0x4014000000000000, 0x3ff6135f68d4c0cc), (0x4024000000000000, 0x3ff95bb8f6d46053), (0x3fb999999999999a, 0x3fe430cd74f6d478), (0x3e112e0be826d695, 0x3f903ab3d12bc2c3), (0x40fe240c9fbe76c9, 0x4024dc63c8dbe6a5), (0x3ff0000000000001, 0x3ff0000000000000), (0x4005bf0a8b145769, 0x3ff38add9e58ac8d), (0x7e37e43c8800759c, 0x4c63e9e4e4c2f36f)];
        const EXP: &[(u64, u64)] = &[(0x0000000000000000, 0x3ff0000000000000), (0x3fb999999999999a, 0x3ff1aec7b35a00d4), (0x3fe0000000000000, 0x3ffa61298e1e069c), (0x3ff0000000000000, 0x4005bf0a8b145769), (0xbff0000000000000, 0x3fd78b56362cef38), (0x4000000000000000, 0x401d8e64b8d4ddae), (0x400c000000000000, 0x40408ec721396bdb), (0xbfd5096bb98c7e28, 0x3fe709159eb956c3), (0x3e112e0be826d695, 0x3ff000000044b830), (0x4018000000000000, 0x407936dc5690c08f), (0x3fe6a09e667f3bcd, 0x4000399458f5a0d7), (0x3ff3c0ca428c59fb, 0x400b7ec1cd28ead9)];
        let check = |name: &str, cases: &[(u64, u64)], f: &dyn Fn(f64) -> f64| {
            for (x, want) in cases {
                assert_eq!(f(f64::from_bits(*x)).to_bits(), *want, "{name}({x:016x})");
            }
        };
        check("erf", ERF, &erf);
        check("ln", LN, &f64::ln);
        check("log2", LOG2, &f64::log2);
        check("powf 0.2", POWER_ONE_FIFTH, &|x| x.powf(0.2));
        check("exp", EXP, &f64::exp);
    }

    #[test]
    fn json_text_matches_python() {
        let text = serde_json::to_string(&[PyFloat(1e-5), PyFloat(3.0), PyFloat(1e16), PyFloat(0.1)]).unwrap();
        assert_eq!(text, "[1e-05,3.0,1e+16,0.1]");
    }
}
