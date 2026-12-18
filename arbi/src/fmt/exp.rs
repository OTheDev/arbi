use crate::{base::DEC, Arbi, DDigit, SDDigit};
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt::{self, Write};

/// Outputs an `Arbi` integer in scientific notation, with a lowercase `e`,
/// as for primitive integers.
///
/// A precision rounds to nearest, ties to even.
///
/// # Examples
/// ```
/// use arbi::{Arbi, Pow};
///
/// let a = Arbi::from(9876500);
/// assert_eq!(format!("{a:e}"), "9.8765e6");
/// assert_eq!(format!("{:e}", -&a), "-9.8765e6");
/// assert_eq!(format!("{a:.2e}"), "9.88e6");
/// assert_eq!(format!("{a:.6e}"), "9.876500e6");
/// assert_eq!(format!("{a:+12.1e}"), "      +9.9e6");
///
/// let googol = Arbi::from(10).pow(100_usize);
/// assert_eq!(format!("{googol:e}"), "1e100");
/// assert_eq!(format!("{:.3e}", googol - 1), "1.000e100");
///
/// assert_eq!(format!("{:e}", Arbi::zero()), "0e0");
/// ```
impl fmt::LowerExp for Arbi {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.precision().is_none() {
            match self.small_value() {
                Some(SmallValue::Unsigned(value)) => {
                    return fmt::LowerExp::fmt(&value, f)
                }
                Some(SmallValue::Signed(value)) => {
                    return fmt::LowerExp::fmt(&value, f)
                }
                None => {}
            }
        }
        self.fmt_exp(f, 'e')
    }
}

/// Outputs an `Arbi` integer in scientific notation, with an uppercase `E`,
/// as for primitive integers.
///
/// A precision rounds to nearest, ties to even.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// let a = Arbi::from(-9876500);
/// assert_eq!(format!("{a:E}"), "-9.8765E6");
/// assert_eq!(format!("{a:.2E}"), "-9.88E6");
/// ```
impl fmt::UpperExp for Arbi {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.precision().is_none() {
            match self.small_value() {
                Some(SmallValue::Unsigned(value)) => {
                    return fmt::UpperExp::fmt(&value, f)
                }
                Some(SmallValue::Signed(value)) => {
                    return fmt::UpperExp::fmt(&value, f)
                }
                None => {}
            }
        }
        self.fmt_exp(f, 'E')
    }
}

enum SmallValue {
    Unsigned(DDigit),
    Signed(SDDigit),
}

impl Arbi {
    fn small_value(&self) -> Option<SmallValue> {
        let magnitude = self.vec.as_inline()?;
        if !self.is_negative() {
            Some(SmallValue::Unsigned(magnitude))
        } else if magnitude <= SDDigit::MAX as DDigit {
            Some(SmallValue::Signed(-(magnitude as SDDigit)))
        } else {
            None
        }
    }

    /// Scientific notation with `marker` dividing the significand and
    /// exponent.
    ///
    /// Rounding checked to match Rust 1.100. Rounding found to be different
    /// in earlier rust versions.
    fn fmt_exp(&self, f: &mut fmt::Formatter<'_>, marker: char) -> fmt::Result {
        let string = self.to_string_base(DEC);
        let digits = string.strip_prefix('-').unwrap_or(&string).as_bytes();
        let mut exponent = digits.len() - 1;

        // Significant digits
        let mut len = digits.len();
        while len > 1 && digits[len - 1] == b'0' {
            len -= 1;
        }
        let mut significand: Vec<u8> = digits[..len].to_vec();

        if let Some(precision) = f.precision() {
            let keep = precision.saturating_add(1);
            if significand.len() <= keep {
                significand.resize(keep, b'0');
            } else {
                // Round to `keep` digits, to nearest (ties go to even)
                let round_up = match significand[keep..].cmp(b"5") {
                    Ordering::Less => false,
                    Ordering::Greater => true,
                    Ordering::Equal => significand[keep - 1] % 2 == 1,
                };
                significand.truncate(keep);
                if round_up {
                    // Add 1 to last
                    let mut carried_out = true;
                    for digit in significand.iter_mut().rev() {
                        if *digit == b'9' {
                            *digit = b'0';
                        } else {
                            *digit += 1;
                            carried_out = false;
                            break;
                        }
                    }
                    if carried_out {
                        // 9.999... became 10.000...
                        significand[0] = b'1';
                        exponent += 1;
                    }
                }
            }
        }

        let mut output = String::with_capacity(significand.len() + 24);
        output.push(significand[0] as char);
        if significand.len() > 1 {
            output.push('.');
            output.extend(significand[1..].iter().map(|&digit| digit as char));
        }
        output.push(marker);
        write!(output, "{}", exponent)?;
        f.pad_integral(!self.is_negative(), "", &output)
    }
}

#[cfg(test)]
mod tests {
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{Arbi, DDigit, Digit, Pow, SDDigit};
    use alloc::format;
    use alloc::string::{String, ToString};

    macro_rules! check_against_primitive {
        ($value:expr, $($spec:literal),*) => {{
            let value = $value;
            let inline = Arbi::from(value);
            let allocated = {
                let mut digits = inline.vec.to_vec();
                digits.reserve(8);
                Arbi::from_digits(digits, inline.is_negative())
            };
            assert_eq!(inline, allocated);
            $(
                let expected = format!($spec, value);
                assert_eq!(format!($spec, inline), expected, "{}", value);
                assert_eq!(format!($spec, allocated), expected, "{}", value);
            )*
        }};
    }

    macro_rules! check_all_specs {
        ($value:expr) => {
            check_against_primitive!(
                $value, "{:e}", "{:E}", "{:+e}", "{:#e}", "{:30e}", "{:<30E}",
                "{:^30e}", "{:>30e}", "{:030e}", "{:+030E}", "{:*^50e}",
                "{:1e}"
            )
        };
    }

    #[test]
    fn without_a_precision_matches_primitive_integers() {
        for value in [
            0 as DDigit,
            1,
            9,
            10,
            11,
            100,
            1200,
            1234,
            1_000_000,
            1_000_001,
            Digit::MAX as DDigit,
            Digit::MAX as DDigit + 1,
            DDigit::MAX - 1,
            DDigit::MAX,
        ] {
            check_all_specs!(value);
        }
        for value in [
            -1 as SDDigit,
            -10,
            -1200,
            -1234,
            -(Digit::MAX as SDDigit),
            -(Digit::MAX as SDDigit) - 1,
            SDDigit::MAX,
            SDDigit::MIN + 1,
            SDDigit::MIN,
        ] {
            check_all_specs!(value);
        }

        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(DDigit::MIN, DDigit::MAX);
        let signed_die = get_uniform_die(SDDigit::MIN, SDDigit::MAX);
        for i in 0..2000_u32 {
            let shift = i % DDigit::BITS;
            let zeros = (10 as DDigit).pow(i % 7);
            check_all_specs!((die.sample(&mut rng) >> shift) / zeros * zeros);
            check_all_specs!(
                (signed_die.sample(&mut rng) >> shift) / zeros as SDDigit
                    * zeros as SDDigit
            );
        }
    }

    /// The output of the primitive integer types in Rust 1.100.
    #[test]
    fn with_a_precision() {
        let cases: [(i128, usize, &str); 28] = [
            (125, 1, "1.2e2"),
            (175, 1, "1.8e2"),
            (1251, 1, "1.3e3"),
            (1250, 1, "1.2e3"),
            (1350, 1, "1.4e3"),
            (99, 0, "1e2"),
            (995, 1, "1.0e3"),
            (999, 1, "1.0e3"),
            (15, 0, "2e1"),
            (25, 0, "2e1"),
            (5, 0, "5e0"),
            (0, 0, "0e0"),
            (0, 3, "0.000e0"),
            (1, 3, "1.000e0"),
            (1200, 1, "1.2e3"),
            (1000, 2, "1.00e3"),
            (123456, 2, "1.23e5"),
            (-125, 1, "-1.2e2"),
            (-99, 0, "-1e2"),
            (9995, 2, "1.00e4"),
            (19, 0, "2e1"),
            (95, 0, "1e2"),
            (18446744073709551615, 5, "1.84467e19"),
            (i128::MAX, 10, "1.7014118346e38"),
            (i128::MIN, 3, "-1.701e38"),
            (1050, 2, "1.05e3"),
            (1150, 2, "1.15e3"),
            (100500, 2, "1.00e5"),
        ];
        for (value, precision, expected) in cases {
            let a = Arbi::from(value);
            assert_eq!(format!("{:.*e}", precision, a), expected);
            assert_eq!(
                format!("{:.*E}", precision, a),
                expected.replace('e', "E")
            );
        }

        assert_eq!(format!("{:10.2e}", Arbi::from(123456)), "    1.23e5");
        assert_eq!(format!("{:<10.2E}", Arbi::from(-123456)), "-1.23E5   ");
        assert_eq!(format!("{:+010.1e}", Arbi::from(987654)), "+00009.9e5");
    }

    #[test]
    fn rounding_agrees_with_integer_arithmetic() {
        for n in 0..=99_999_u32 {
            let decimal = n.to_string();
            let exponent = decimal.len() - 1;
            for precision in 0..=6_usize {
                let (digits, exponent) = if precision >= exponent {
                    let zeros = "0".repeat(precision - exponent);
                    (format!("{}{}", decimal, zeros), exponent)
                } else {
                    let unit = 10_u32.pow((exponent - precision) as u32);
                    let (quotient, remainder) = (n / unit, n % unit);
                    let rounded = match (2 * remainder).cmp(&unit) {
                        core::cmp::Ordering::Less => quotient,
                        core::cmp::Ordering::Greater => quotient + 1,
                        core::cmp::Ordering::Equal => quotient + quotient % 2,
                    };
                    let digits = rounded.to_string();
                    if digits.len() > precision + 1 {
                        (digits[..precision + 1].to_string(), exponent + 1)
                    } else {
                        (digits, exponent)
                    }
                };
                let point = if precision == 0 { "" } else { "." };
                let expected = format!(
                    "{}{}{}e{}",
                    &digits[..1],
                    point,
                    &digits[1..],
                    exponent
                );
                let a = Arbi::from(n);
                assert_eq!(format!("{:.*e}", precision, a), expected);
                assert_eq!(
                    format!("{:.*e}", precision, -a),
                    if n == 0 {
                        expected
                    } else {
                        format!("-{}", expected)
                    }
                );
            }
        }
    }

    #[test]
    fn integers_of_many_digits() {
        let ten = Arbi::from(10);
        for exponent in [39_usize, 40, 100, 1000] {
            let power = (&ten).pow(exponent);
            assert_eq!(format!("{:e}", power), format!("1e{}", exponent));
            assert_eq!(format!("{:E}", -&power), format!("-1E{}", exponent));
            assert_eq!(format!("{:.2e}", power), format!("1.00e{}", exponent));

            let nines = &power - 1;
            let digits = "9".repeat(exponent - 1);
            assert_eq!(
                format!("{:e}", nines),
                format!("9.{}e{}", digits, exponent - 1)
            );
            assert_eq!(format!("{:.0e}", nines), format!("1e{}", exponent));
            assert_eq!(
                format!("{:.5e}", nines),
                format!("1.00000e{}", exponent)
            );
            assert_eq!(
                format!("{:.*e}", exponent - 1, nines),
                format!("9.{}e{}", digits, exponent - 1)
            );
            assert_eq!(
                format!("{:.*e}", exponent + 1, nines),
                format!("9.{}00e{}", digits, exponent - 1)
            );

            let half = &power * 5;
            for (leading, tie, below, above) in
                [(12_u32, "1.2", "1.2", "1.3"), (13, "1.4", "1.3", "1.4")]
            {
                let value = (&power * leading) * 10 + &half;
                let e = exponent + 2;
                assert_eq!(format!("{:.1e}", value), format!("{}e{}", tie, e));
                assert_eq!(
                    format!("{:.1e}", &value - 1),
                    format!("{}e{}", below, e)
                );
                assert_eq!(
                    format!("{:.1e}", &value + 1),
                    format!("{}e{}", above, e)
                );
            }
        }
    }

    #[test]
    fn digits_agree_with_the_decimal_string() {
        for _ in 0..200 {
            let a = crate::util::test::random_arbi(700);
            let decimal = a.abs_ref().to_string();
            let output = format!("{:e}", a);
            let (significand, exponent) = output.split_once('e').unwrap();
            assert_eq!(exponent, (decimal.len() - 1).to_string());
            assert_eq!(significand.starts_with('-'), a.is_negative());
            let digits: String =
                significand.chars().filter(char::is_ascii_digit).collect();
            let expected = decimal.trim_end_matches('0');
            assert_eq!(
                digits,
                if expected.is_empty() { "0" } else { expected }
            );
        }
    }
}
