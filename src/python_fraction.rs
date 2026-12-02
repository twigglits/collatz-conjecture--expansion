//! An exact rational number that behaves as Python's `fractions.Fraction` does in the verifiers:
//! always reduced, with a positive denominator, written by `Display` as Python's `str` writes it
//! (`3/4`, or `2` for an integer). The tests compare with values recorded from Python 3.15.2 on
//! 2026-12-02.

use crate::python_float;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::fmt;
use std::iter::Sum;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fraction {
    numerator: BigInt,
    denominator: BigInt,
}

/// `p*a + q*b`, where the caller knows that the result is not negative.
fn combination(p: i128, a: &BigUint, q: i128, b: &BigUint) -> BigUint {
    let term = |coefficient: i128, value: &BigUint| value * BigUint::from(coefficient.unsigned_abs());
    match (p >= 0, q >= 0) {
        (true, true) => term(p, a) + term(q, b),
        (true, false) => term(p, a) - term(q, b),
        (false, true) => term(q, b) - term(p, a),
        (false, false) => panic!("both coefficients are negative"),
    }
}

/// The greatest common divisor, by Lehmer's method (Knuth, volume 2, section 4.5.2, algorithm L):
/// most steps of Euclid's algorithm are done on the leading 63 bits, and their combined effect is
/// then applied to the whole numbers at once. Fractions of tens of thousands of bits occur in the
/// verifiers, and plain Euclid takes minutes there.
pub fn gcd_magnitude(a: &BigUint, b: &BigUint) -> BigUint {
    let (mut a, mut b) = if a >= b { (a.clone(), b.clone()) } else { (b.clone(), a.clone()) };
    while b.bits() > 64 {
        let shift = a.bits() - 63;
        let leading = |value: &BigUint| i128::from((value >> shift).to_u64().expect("at most 63 bits"));
        let (mut x, mut y) = (leading(&a), leading(&b));
        let (mut p, mut q, mut r, mut s) = (1i128, 0i128, 0i128, 1i128);
        loop {
            if y + r == 0 || y + s == 0 {
                break;
            }
            let quotient = (x + p) / (y + r);
            if quotient != (x + q) / (y + s) {
                break;
            }
            (p, r) = (r, p - quotient * r);
            (q, s) = (s, q - quotient * s);
            (x, y) = (y, x - quotient * y);
        }
        if q == 0 {
            let remainder = &a % &b;
            a = b;
            b = remainder;
        } else {
            let (first, second) = (combination(p, &a, q, &b), combination(r, &a, s, &b));
            a = first;
            b = second;
        }
    }
    if b.is_zero() {
        return a;
    }
    let mut y = b.to_u64().expect("at most 64 bits");
    let mut x = (&a % y).to_u64().expect("a remainder below 2^64");
    while x != 0 {
        (x, y) = (y % x, x);
    }
    BigUint::from(y)
}

fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
    BigInt::from(gcd_magnitude(a.magnitude(), b.magnitude()))
}

impl Fraction {
    /// `Fraction(numerator, denominator)`. Panics for a zero denominator, where Python raises.
    pub fn new(numerator: impl Into<BigInt>, denominator: impl Into<BigInt>) -> Fraction {
        let (mut numerator, mut denominator) = (numerator.into(), denominator.into());
        assert!(!denominator.is_zero(), "Fraction with denominator zero");
        let divisor = gcd(&numerator, &denominator);
        if !divisor.is_one() {
            numerator /= &divisor;
            denominator /= &divisor;
        }
        if denominator.is_negative() {
            numerator = -numerator;
            denominator = -denominator;
        }
        Fraction { numerator, denominator }
    }

    /// `Fraction(n)` for an integer.
    pub fn from_int(n: impl Into<BigInt>) -> Fraction {
        Fraction { numerator: n.into(), denominator: BigInt::one() }
    }

    pub fn zero() -> Fraction {
        Fraction::from_int(0)
    }

    pub fn one() -> Fraction {
        Fraction::from_int(1)
    }

    /// The numerator of the reduced fraction; it carries the sign.
    pub fn numerator(&self) -> &BigInt {
        &self.numerator
    }

    /// The denominator of the reduced fraction; it is positive.
    pub fn denominator(&self) -> &BigInt {
        &self.denominator
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    pub fn is_positive(&self) -> bool {
        self.numerator.is_positive()
    }

    pub fn is_negative(&self) -> bool {
        self.numerator.is_negative()
    }

    /// Whether the value is an integer.
    pub fn is_integer(&self) -> bool {
        self.denominator.is_one()
    }

    /// `math.floor(x)`: the largest integer not above the value.
    pub fn floor(&self) -> BigInt {
        let quotient = &self.numerator / &self.denominator;
        if self.numerator.is_negative() && !(&self.numerator % &self.denominator).is_zero() {
            quotient - 1
        } else {
            quotient
        }
    }

    /// `math.ceil(x)`: the smallest integer not below the value.
    pub fn ceil(&self) -> BigInt {
        -(-self).floor()
    }

    /// `abs(x)`.
    pub fn abs(&self) -> Fraction {
        Fraction { numerator: self.numerator.abs(), denominator: self.denominator.clone() }
    }

    /// `x ** exponent` for an integer exponent. Panics for zero to a negative power.
    pub fn pow(&self, exponent: i64) -> Fraction {
        let size = u32::try_from(exponent.unsigned_abs()).expect("a small exponent");
        let (numerator, denominator) = (self.numerator.pow(size), self.denominator.pow(size));
        if exponent >= 0 {
            Fraction { numerator, denominator }
        } else {
            Fraction::new(denominator, numerator)
        }
    }

    /// `float(x)`: the nearest double, ties to even.
    pub fn to_f64(&self) -> f64 {
        python_float::quotient(&self.numerator, &self.denominator)
    }
}

/// `str(x)` in Python: `numerator/denominator`, or the numerator alone for an integer.
impl fmt::Display for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator.is_one() {
            write!(f, "{}", self.numerator)
        } else {
            write!(f, "{}/{}", self.numerator, self.denominator)
        }
    }
}

impl Ord for Fraction {
    fn cmp(&self, other: &Fraction) -> Ordering {
        (&self.numerator * &other.denominator).cmp(&(&other.numerator * &self.denominator))
    }
}

impl PartialOrd for Fraction {
    fn partial_cmp(&self, other: &Fraction) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl From<BigInt> for Fraction {
    fn from(n: BigInt) -> Fraction {
        Fraction::from_int(n)
    }
}

impl From<i64> for Fraction {
    fn from(n: i64) -> Fraction {
        Fraction::from_int(n)
    }
}

impl Neg for &Fraction {
    type Output = Fraction;
    fn neg(self) -> Fraction {
        Fraction { numerator: -&self.numerator, denominator: self.denominator.clone() }
    }
}

impl Neg for Fraction {
    type Output = Fraction;
    fn neg(self) -> Fraction {
        Fraction { numerator: -self.numerator, denominator: self.denominator }
    }
}

// The four operations follow CPython's `fractions.py`: common divisors are taken out of the
// operands, which are half the size of the products, and the results need no further reduction.

/// `a + b` for `subtract = false`, `a - b` for `subtract = true`.
fn add_or_subtract(a: &Fraction, b: &Fraction, subtract: bool) -> Fraction {
    let combine = |x: BigInt, y: BigInt| if subtract { x - y } else { x + y };
    let common = gcd(&a.denominator, &b.denominator);
    if common.is_one() {
        return Fraction {
            numerator: combine(&a.numerator * &b.denominator, &a.denominator * &b.numerator),
            denominator: &a.denominator * &b.denominator,
        };
    }
    let scaled = &a.denominator / &common;
    let total = combine(&a.numerator * (&b.denominator / &common), &b.numerator * &scaled);
    let second = gcd(&total, &common);
    if second.is_one() {
        Fraction { numerator: total, denominator: scaled * &b.denominator }
    } else {
        Fraction { numerator: total / &second, denominator: scaled * (&b.denominator / &second) }
    }
}

fn add(a: &Fraction, b: &Fraction) -> Fraction {
    add_or_subtract(a, b, false)
}

fn sub(a: &Fraction, b: &Fraction) -> Fraction {
    add_or_subtract(a, b, true)
}

/// `(x / g, y / g)` for the greatest common divisor `g` of `x` and `y`.
fn cancelled(x: &BigInt, y: &BigInt) -> (BigInt, BigInt) {
    let common = gcd(x, y);
    if common.is_one() { (x.clone(), y.clone()) } else { (x / &common, y / &common) }
}

fn mul(a: &Fraction, b: &Fraction) -> Fraction {
    let (first, bottom_second) = cancelled(&a.numerator, &b.denominator);
    let (second, bottom_first) = cancelled(&b.numerator, &a.denominator);
    Fraction { numerator: first * second, denominator: bottom_second * bottom_first }
}

/// Panics for a zero divisor, where Python raises.
fn div(a: &Fraction, b: &Fraction) -> Fraction {
    assert!(!b.numerator.is_zero(), "Fraction division by zero");
    let (top, divisor_top) = cancelled(&a.numerator, &b.numerator);
    let (divisor_bottom, bottom) = cancelled(&b.denominator, &a.denominator);
    let (numerator, denominator) = (top * divisor_bottom, divisor_top * bottom);
    if denominator.is_negative() {
        Fraction { numerator: -numerator, denominator: -denominator }
    } else {
        Fraction { numerator, denominator }
    }
}

macro_rules! operator {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident, $function:ident) => {
        impl $trait<&Fraction> for &Fraction {
            type Output = Fraction;
            fn $method(self, other: &Fraction) -> Fraction {
                $function(self, other)
            }
        }
        impl $trait<Fraction> for &Fraction {
            type Output = Fraction;
            fn $method(self, other: Fraction) -> Fraction {
                $function(self, &other)
            }
        }
        impl $trait<&Fraction> for Fraction {
            type Output = Fraction;
            fn $method(self, other: &Fraction) -> Fraction {
                $function(&self, other)
            }
        }
        impl $trait<Fraction> for Fraction {
            type Output = Fraction;
            fn $method(self, other: Fraction) -> Fraction {
                $function(&self, &other)
            }
        }
        impl $assign_trait<&Fraction> for Fraction {
            fn $assign_method(&mut self, other: &Fraction) {
                *self = $function(self, other);
            }
        }
        impl $assign_trait<Fraction> for Fraction {
            fn $assign_method(&mut self, other: Fraction) {
                *self = $function(self, &other);
            }
        }
    };
}

operator!(Add, add, AddAssign, add_assign, add);
operator!(Sub, sub, SubAssign, sub_assign, sub);
operator!(Mul, mul, MulAssign, mul_assign, mul);
operator!(Div, div, DivAssign, div_assign, div);

impl Sum for Fraction {
    fn sum<I: Iterator<Item = Fraction>>(items: I) -> Fraction {
        items.fold(Fraction::zero(), |total, item| total + item)
    }
}

impl<'a> Sum<&'a Fraction> for Fraction {
    fn sum<I: Iterator<Item = &'a Fraction>>(items: I) -> Fraction {
        items.fold(Fraction::zero(), |total, item| total + item)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    fn fraction(n: &str, d: &str) -> Fraction {
        Fraction::new(BigInt::from_str(n).unwrap(), BigInt::from_str(d).unwrap())
    }

    /// `(a, b, a + b, a - b, a * b, a / b, sign of a - b)`, the results as Python's `str` writes
    /// them, with `a` and `b` given as numerator and denominator.
    const PAIRS: &[(&str, &str, &str, &str, &str, &str, &str, &str, i32)] = &[
        ("1", "3", "1", "6", "1/2", "1/6", "1/18", "2", 1),
        ("-7", "4", "5", "12", "-4/3", "-13/6", "-35/48", "-21/5", -1),
        ("0", "1", "3", "7", "3/7", "-3/7", "0", "0", -1),
        ("22", "7", "-22", "7", "0", "44/7", "-484/49", "-1", 1),
        ("1000000000000000000000000000000", "3", "7", "100000000000000000000", "100000000000000000000000000000000000000000000000021/300000000000000000000", "99999999999999999999999999999999999999999999999979/300000000000000000000", "70000000000/3", "100000000000000000000000000000000000000000000000000/21", 1),
        ("3", "2", "3", "2", "3", "0", "9/4", "1", 0),
        ("5", "1", "-2", "1", "3", "7", "-10", "-5/2", 1),
        ("1", "1180591620717411303424", "717897987691852588770249", "2", "423772174399446219826470374844156500181516289/1180591620717411303424", "-423772174399446219826470374844156500181516287/1180591620717411303424", "717897987691852588770249/2361183241434822606848", "1/423772174399446219826470374844156500181516288", -1),
        ("21", "22", "106", "19", "2731/418", "-1933/418", "1113/209", "399/2332", -1),
        ("90", "17", "246", "131", "15972/2227", "7608/2227", "22140/2227", "1965/697", 1),
        ("127", "55", "211", "251", "43482/13805", "20272/13805", "26797/13805", "31877/11605", 1),
        ("218292030997", "159791109630", "239007016927", "366808478748", "19710427376157059076461/9768788973472532190540", "2326676187149961613597/3256262991157510730180", "52173327147529187686219/58612733840835193143240", "13345227968803471958626/6365199407353587117835", 1),
        ("-174404855883", "684644336732", "204295458966", "73513071145", "127048692422576141743077/50330307835200852798140", "-152690765579697043335147/50330307835200852798140", "-17815060039258285098489/25165153917600426399070", "-4273678859520150265345/46623243000378864179704", -1),
        ("777051498867", "748769563084", "-983791403177", "917448465456", "-5932088476705926719879/171739371657893846706576", "362384441084612863039055/171739371657893846706576", "-254818861470385651900153/228985828877191795608768", "-178226176303953468159588/184158264780659394879467", 1),
        ("-201171522244306221916", "29364317317749286175", "-647717728949697766553", "908128710635066627572", "-201709424037426282636680828496258296572727/26666579624446617327460700158567573417100", "-163669846187004586060855054285843215963177/26666579624446617327460700158567573417100", "32575590379358908091295025955656695093887/6666644906111654331865175039641893354275", "182689635112215434348767941391050756267952/19019788925210848287912887105207540304775", -1),
        ("160379375615717620768", "212516360311798684355", "-267338984992884886623", "735850792457570214335", "12240276516107531672834116724127053685223/31276066429127117072949714117937672245785", "34965839740162917993520216310132949238489/31276066429127117072949714117937672245785", "-42875659490898581341893740425018990186464/156380332145635585364748570589688361228925", "-23603058128135224833177166517130001461856/11362781612027693160343049793002947776633", 1),
        ("787948568511984602994", "263993749175284405223", "-281718076747858217652", "97769568840402380777", "2665580520711386242950592037061062649942/25810555033428887892944848099489613598271", "151409203102946594486401094373588461842734/25810555033428887892944848099489613598271", "-221979355297424297345911134540359662850088/25810555033428887892944848099489613598271", "-12839565301971498394112640534220793707723/12395301881852934020287541861377283266066", 1),
        ("-74616090247976440122795176597060013360729780179259170146219", "98989212917745037697640834011514005899089888243090158641141", "-952146484845066417083730642917255828431181582154846779272145", "181903958527268948107958328574246603554824941839594130836906", "-107825193303145641708658994111603932316075618575866474494792066724703013415133402977663621393099626835376261103093875859/18006529681236488961234221501650814983288173649095550985229751866186064032454006987724789352012927763523372410052749746", "80679268931275914976528046618479793451784558237430624000334960673377750992971957337009389312073261910938682813370759031/18006529681236488961234221501650814983288173649095550985229751866186064032454006987724789352012927763523372410052749746", "71045448042493007620409700612470386577231279824131989043583295786196618010467129847479071372178010868697458038043769755/18006529681236488961234221501650814983288173649095550985229751866186064032454006987724789352012927763523372410052749746", "13572962185934863366065473746562069432145530169217925247228553025662631211080722820327116040513182462218789144861558414/94252231117210778342593520365041862883930088406648549247563513699040382204052680157336505352586444373157471958232317445", 1),
        ("297385196124662995531480459206066721292168326802953369560509", "526645320259881878938688022787929255932053097347201807017745", "-2594479832630237791369713218749128544147576886498041884823", "7694519739809270863656341407985538254038764904837236941927", "921865599544914581261786808111374135987344545261855229361044744695949553128152227027658453596761438364817614738376708/4052282812617836440469428485559742638497148907814215330953482384561523984683222975868063946356459088279545231623494615", "3654606924271627215430736563029241334565802111222579963388432149195753507965082076526700205055655924473096071552744978/4052282812617836440469428485559742638497148907814215330953482384561523984683222975868063946356459088279545231623494615", "-771559893868226088894788777503031980275966482210292818743124031960422345991701790632777560501368232693868777507254907/4052282812617836440469428485559742638497148907814215330953482384561523984683222975868063946356459088279545231623494615", "-2288236261908270898346261685570307735276573328242217596374738446945851530546617151777179329326208681418956843145560843/1366370662363356317084474877458933599289228782980362367013693702249901977418464924749520875729447243054139228407184135", 1),
        ("55999484135230840770502130083902944410455947192650681993345", "541976155800817702108771506801496351992475947847377507497349", "615002081974431463964845849356184632532328665974899874750373", "809757015199107283718072910202621398001112524926095918410923", "42073604369337334929289330467483123786002862657349082161030006318954446501304513460674513937700827938638144636643952068/48763221581150719693357990885126140312696414634329085749404700435753330975429748221263968772499374590497023581635015903", "-31996721007996382232835722748742236986251102340212505698367797429731391611539677790794210394687692486420699333874772638/48763221581150719693357990885126140312696414634329085749404700435753330975429748221263968772499374590497023581635015903", "34439799332661111796407601265218440329637692351188216748130039102717400549658496347058861937669746798541979537922267685/438868994230356477240221917966135262814267731708961771744642303921779978778867733991375718952494371314473212234715143127", "5038441680670476348226803859370443399875880158568288231331104444611527444882417834940151771506567726108722651384589715/37035162688666858581062526608112680386126982498780793929698901874342919056422095625734362166194260212529421985259362353", -1),
    ];

    /// `(x, str(x), floor, ceil, abs, -x, x ** 3, x ** -2, repr(float(x)))`; `-` where Python raises.
    const SINGLES: &[(&str, &str, &str, &str, &str, &str, &str, &str, &str, &str)] = &[
        ("7", "2", "7/2", "3", "4", "7/2", "-7/2", "343/8", "4/49", "3.5"),
        ("-7", "2", "-7/2", "-4", "-3", "7/2", "7/2", "-343/8", "4/49", "-3.5"),
        ("2", "1", "2", "2", "2", "2", "-2", "8", "1/4", "2.0"),
        ("-2", "1", "-2", "-2", "-2", "2", "2", "-8", "1/4", "-2.0"),
        ("0", "1", "0", "0", "0", "0", "0", "0", "-", "0.0"),
        ("1", "3", "1/3", "0", "1", "1/3", "-1/3", "1/27", "9", "0.3333333333333333"),
        ("-1", "3", "-1/3", "-1", "0", "1/3", "1/3", "-1/27", "9", "-0.3333333333333333"),
        ("10000000000000000000000001", "100000", "10000000000000000000000001/100000", "100000000000000000000", "100000000000000000001", "10000000000000000000000001/100000", "-10000000000000000000000001/100000", "1000000000000000000000000300000000000000000000000030000000000000000000000001/1000000000000000", "10000000000/100000000000000000000000020000000000000000000000001", "1e+20"),
        ("-10000000000000000000000001", "100000", "-10000000000000000000000001/100000", "-100000000000000000001", "-100000000000000000000", "10000000000000000000000001/100000", "10000000000000000000000001/100000", "-1000000000000000000000000300000000000000000000000030000000000000000000000001/1000000000000000", "10000000000/100000000000000000000000020000000000000000000000001", "-1e+20"),
        ("123456789", "1000", "123456789/1000", "123456", "123457", "123456789/1000", "-123456789/1000", "1881676371789154860897069/1000000000", "1000000/15241578750190521", "123456.789"),
        ("1", "1152921504606846976", "1/1152921504606846976", "0", "1", "1/1152921504606846976", "-1/1152921504606846976", "1/1532495540865888858358347027150309183618739122183602176", "1329227995784915872903807060280344576", "8.673617379884035e-19"),
        ("-5", "1", "-5", "-5", "-5", "5", "5", "-125", "1/25", "-5.0"),
    ];

    #[test]
    fn arithmetic_and_order_match_python() {
        for (an, ad, bn, bd, sum, difference, product, quotient, sign) in PAIRS {
            let (a, b) = (fraction(an, ad), fraction(bn, bd));
            assert_eq!((&a + &b).to_string(), *sum);
            assert_eq!((&a - &b).to_string(), *difference);
            assert_eq!((&a * &b).to_string(), *product);
            assert_eq!((&a / &b).to_string(), *quotient);
            assert_eq!(a.cmp(&b) as i32, *sign);
            let mut c = a.clone();
            c += &b;
            c -= b.clone();
            c *= &b;
            c /= &b;
            assert_eq!(c, a);
            assert_eq!([a.clone(), b.clone()].iter().sum::<Fraction>().to_string(), *sum);
        }
    }

    #[test]
    fn single_values_match_python() {
        for (n, d, text, floor, ceil, abs, negative, cube, inverse_square, float) in SINGLES {
            let x = fraction(n, d);
            assert_eq!(x.to_string(), *text);
            assert_eq!(x.floor().to_string(), *floor);
            assert_eq!(x.ceil().to_string(), *ceil);
            assert_eq!(x.abs().to_string(), *abs);
            assert_eq!((-&x).to_string(), *negative);
            assert_eq!(x.pow(3).to_string(), *cube);
            if *inverse_square != "-" {
                assert_eq!(x.pow(-2).to_string(), *inverse_square);
            }
            assert_eq!(python_float::repr(x.to_f64()), *float);
        }
    }

    /// Lehmer's gcd against plain Euclid, on numbers from one bit to several thousand bits,
    /// with and without a large common factor.
    #[test]
    fn the_gcd_agrees_with_plain_euclid() {
        fn euclid(a: &BigUint, b: &BigUint) -> BigUint {
            let (mut a, mut b) = (a.clone(), b.clone());
            while !b.is_zero() {
                (a, b) = (b.clone(), a % &b);
            }
            a
        }
        let mut state = 20_261_202u64;
        let mut random = |bits: u64| {
            let mut value = BigUint::zero();
            for _ in 0..bits.div_ceil(32) {
                state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                value = (value << 32u32) | BigUint::from(state >> 32);
            }
            value >> (bits.div_ceil(32) * 32 - bits)
        };
        for bits in [1u64, 31, 63, 64, 65, 127, 128, 129, 200, 1000, 5000] {
            for other in [1u64, 64, 65, 300, bits] {
                for factor in [1u64, 70, 900] {
                    let (a, b, c) = (random(bits), random(other), random(factor) + 1u32);
                    let (a, b) = (a * &c, b * &c);
                    assert_eq!(gcd_magnitude(&a, &b), euclid(&a, &b), "{a} {b}");
                    assert_eq!(gcd_magnitude(&b, &a), euclid(&a, &b));
                }
            }
        }
        let big = BigUint::from(3u32).pow(4000);
        assert_eq!(gcd_magnitude(&(&big * 6u32), &(&big * 10u32)), &big * 2u32);
        assert_eq!(gcd_magnitude(&BigUint::zero(), &big), big);
        assert_eq!(gcd_magnitude(&big, &BigUint::zero()), big);
        assert_eq!(gcd_magnitude(&(BigUint::from(1u32) << 5000u32), &big), BigUint::from(1u32));
    }

    /// The four operations on large operands against the definitions with one final reduction.
    #[test]
    fn large_operations_agree_with_the_definitions() {
        let (two, three, five) = (BigInt::from(2).pow(700), BigInt::from(3).pow(450), BigInt::from(5).pow(300));
        let a = Fraction::new(&two * &five + 7, &three * 14);
        let b = Fraction::new(-(&three * &five) + 3, &two * 21);
        let (an, ad, bn, bd) = (a.numerator(), a.denominator(), b.numerator(), b.denominator());
        assert_eq!(&a + &b, Fraction::new(an * bd + bn * ad, ad * bd));
        assert_eq!(&a - &b, Fraction::new(an * bd - bn * ad, ad * bd));
        assert_eq!(&a * &b, Fraction::new(an * bn, ad * bd));
        assert_eq!(&a / &b, Fraction::new(an * bd, ad * bn));
        for value in [&a + &b, &a - &b, &a * &b, &a / &b] {
            assert!(value.denominator().is_positive());
            assert!(gcd(value.numerator(), value.denominator()).is_one());
        }
    }

    #[test]
    fn fractions_are_reduced_with_a_positive_denominator() {
        assert_eq!(Fraction::new(6, -4).to_string(), "-3/2");
        assert_eq!(Fraction::new(-6, -4).to_string(), "3/2");
        assert_eq!(Fraction::new(0, -5), Fraction::zero());
        assert_eq!(Fraction::new(10, 5), Fraction::from_int(2));
        assert!(Fraction::new(1, 3) < Fraction::new(1, 2) && Fraction::new(-1, 2) < Fraction::new(-1, 3));
    }
}
