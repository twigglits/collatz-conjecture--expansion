//! Python's decimal division, reproduced exactly for the one form the verifiers use:
//! `str(Decimal(n) / Decimal(d))` for integers `n >= 0` and `d > 0`, under a context that differs
//! from the default only in its precision (rounding half to even). The tests compare with values
//! recorded from Python 3.15.2 on 2026-12-02.

use num_bigint::BigUint;
use num_traits::Zero;
use std::cmp::Ordering;
use std::str::FromStr;

fn ten_to(exponent: i64) -> BigUint {
    BigUint::from(10u8).pow(u32::try_from(exponent).expect("a small exponent"))
}

/// The text of `Decimal(n) / Decimal(d)` computed with `precision` significant digits.
pub fn quotient_text(n: &BigUint, d: &BigUint, precision: usize) -> String {
    assert!(!d.is_zero(), "division by zero");
    assert!(precision >= 1, "the precision is at least one digit");
    let length = |x: &BigUint| i64::try_from(x.to_string().len()).unwrap();
    // The steps of `Decimal.__truediv__`: a quotient with one or two digits more than the
    // precision, made inexact-looking when it is inexact, or stripped of zeros when it is exact.
    let shift = length(d) - length(n) + i64::try_from(precision).unwrap() + 1;
    let mut exponent = -shift;
    let (mut coefficient, remainder) = if shift >= 0 {
        let top = n * ten_to(shift);
        (&top / d, &top % d)
    } else {
        let bottom = d * ten_to(-shift);
        (n / &bottom, n % &bottom)
    };
    if !remainder.is_zero() {
        if (&coefficient % 5u8).is_zero() {
            coefficient += 1u8;
        }
    } else {
        while exponent < 0 && (&coefficient % 10u8).is_zero() {
            coefficient /= 10u8;
            exponent += 1;
        }
    }
    // The rounding of `Decimal._fix`: to the precision, half to even.
    let mut digits = coefficient.to_string();
    if digits.len() > precision {
        let dropped = digits.len() - precision;
        let (kept, rest) = digits.split_at(precision);
        let half = format!("5{}", "0".repeat(dropped - 1));
        let up = match rest.cmp(half.as_str()) {
            Ordering::Greater => true,
            Ordering::Equal => kept.ends_with(['1', '3', '5', '7', '9']),
            Ordering::Less => false,
        };
        let mut rounded = BigUint::from_str(kept).unwrap();
        if up {
            rounded += 1u8;
        }
        digits = rounded.to_string();
        exponent += i64::try_from(dropped).unwrap();
        if digits.len() > precision {
            digits.pop();
            exponent += 1;
        }
    }
    // The layout of `Decimal.__str__`.
    let count = i64::try_from(digits.len()).unwrap();
    let left = exponent + count;
    let point = if exponent <= 0 && left > -6 { left } else { 1 };
    let body = if point <= 0 {
        format!("0.{}{digits}", "0".repeat(usize::try_from(-point).unwrap()))
    } else if point >= count {
        format!("{digits}{}", "0".repeat(usize::try_from(point - count).unwrap()))
    } else {
        let at = usize::try_from(point).unwrap();
        format!("{}.{}", &digits[..at], &digits[at..])
    };
    if left == point { body } else { format!("{body}E{:+}", left - point) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(n, d, precision, text)`: Python's `str(Decimal(n) / Decimal(d))` at that precision.
    const CASES: &[(&str, &str, usize, &str)] = &[
        ("1", "3", 30, "0.333333333333333333333333333333"),
        ("2", "3", 30, "0.666666666666666666666666666667"),
        ("1", "4", 30, "0.25"),
        ("1", "8", 5, "0.125"),
        ("1", "7", 10, "0.1428571429"),
        ("22", "7", 28, "3.142857142857142857142857143"),
        ("1", "30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", 30, "3.33333333333333333333333333333E-296"),
        ("10000000000000000000000000000000000000000", "3", 30, "3.33333333333333333333333333333E+39"),
        ("123456789", "1000", 30, "123456.789"),
        ("1", "1024", 30, "0.0009765625"),
        ("999999", "1000000", 3, "1.00"),
        ("99995", "100000", 4, "1.000"),
        ("99985", "100000", 4, "0.9998"),
        ("5", "2", 1, "2"),
        ("15", "10", 1, "2"),
        ("25", "10", 1, "2"),
        ("1", "1", 30, "1"),
        ("100", "1", 30, "100"),
        ("1000000", "1", 3, "1.00E+6"),
        ("12345678", "1", 3, "1.23E+7"),
        ("1", "1000000", 30, "0.000001"),
        ("1", "10000000", 30, "1E-7"),
        ("3", "10000000", 30, "3E-7"),
        ("123", "1000000000", 30, "1.23E-7"),
        ("7", "1180591620717411303424", 30, "5.92923063078010237347825750476E-21"),
        ("1606938044258990275541962092341162602522202993782792835301376", "1000", 30, "1.60693804425899027554196209234E+57"),
        ("1000000000000000000000000000000", "7", 30, "142857142857142857142857142857"),
        ("1", "6", 1, "0.2"),
        ("1", "6", 2, "0.17"),
        ("95", "100", 1, "1"),
        ("85", "100", 1, "0.8"),
        ("149", "100", 2, "1.5"),
        ("151", "100", 2, "1.5"),
        ("999", "1000", 2, "1.0"),
        ("9999999", "10000000", 6, "1.00000"),
        ("81141225446", "865496233380571872290911059633434576066604822160682036030103668304272254987094832085839707", 30, "9.37511017570436585308467464274E-80"),
        ("44060475649", "1586970208543783710378600977860283787797389744750510795165013404510115410103695717951114986", 30, "2.77638958890288416043779380656E-80"),
        ("766531818260848190024092815153610270997009916871227034457525345347805361038524420990565608", "400236967433", 30, "1.91519494857547423222131421109E+78"),
        ("856374910420130377942071523839136948453394727737149242412116761107990833886033605041051322", "361135141814", 30, "2.37134194727911575034696305851E+78"),
        ("11802310632180891451", "10848232359104575453", 30, "1.08794780951346313396012426647"),
        ("12272175148410206001", "1964339997078517960", 30, "6.24748015448553054338144258242"),
        ("1178602694640265652093011962958", "7320697271491322490765848723975509972921962355976097575029181532439826844275388500584496348927587409260895082510430943800479168652125235160277526438910500619760360963273092756496667119216241996668229037419161966122044285077544629649222222608714709277234054099026562716157351146794419368790672675351389", 30, "1.60995961304129811951327266533E-271"),
        ("796647109897499970731631080801", "903762852105499435757626772458771265713216168565299953769281117379025132525130991942424142702143343010628638893380152486475218038824184520354793661789825956504231578453685892460142431223575957891424404992813656792594173338675340215602041731485449048125766164636094603482571152026925460303246840433344", 30, "8.81478042654163588700899113019E-271"),
        ("7476421419449338707348370227392208558521229380869649959209102993717993876674565658774658248056624048223703171376536963361502780305830865394942710869600082958490270257428691716703918478770521348636687040178619697880724465401322560524924329522748551768513782121897759103921524636982627980678126225673341", "269917799438384241620046415503", 30, "2.76988825301831432599644181009E+271"),
        ("10568356646617073764000009803915786919722932680031098552743412325319262863300453294207375549087004350513005143818016235543510204450336574449792847192438891128338387809514284865139136683828670806374738794428353304132216244841163756207762888741861626518038005204627085258086848198467347628963047291113302", "365184982266298150381588458581", 30, "2.89397350926946821605119252247E+271"),
    ];

    #[test]
    fn quotient_text_matches_python() {
        for (n, d, precision, want) in CASES {
            let got = quotient_text(&BigUint::from_str(n).unwrap(), &BigUint::from_str(d).unwrap(), *precision);
            assert_eq!(got, *want, "{n} / {d} at precision {precision}");
        }
    }

    #[test]
    fn zero_is_written_as_python_writes_it() {
        assert_eq!(quotient_text(&BigUint::zero(), &BigUint::from(3u8), 30), "0");
    }
}
