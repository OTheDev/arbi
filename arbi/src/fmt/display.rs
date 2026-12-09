/*
Copyright 2024-2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use crate::{base::DEC, Arbi, DDigit, Digit, SDDigit};
use core::fmt;

/// Outputs the base-10 (decimal) representation of an `Arbi` integer.
///
/// As with primitive integer types, formatting parameters are accepted.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(12345);
/// assert_eq!(format!("{a}"), "12345");
/// let b = Arbi::from(-12345);
/// assert_eq!(format!("{b}"), "-12345");
/// let zero = Arbi::zero();
/// assert_eq!(format!("{zero}"), "0");
/// assert_eq!(format!("{b:>8}"), "  -12345");
/// assert_eq!(format!("{a:+08}"), "+0012345");
/// ```
impl fmt::Display for Arbi {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (&self.vec[..], self.neg) {
            ([], _) => return fmt::Display::fmt(&(0 as Digit), f),
            (&[lo], false) => return fmt::Display::fmt(&lo, f),
            (&[lo], true) => return fmt::Display::fmt(&-(lo as SDDigit), f),
            (&[lo, hi], neg) => {
                let magnitude =
                    ((hi as DDigit) << Digit::BITS) | (lo as DDigit);
                if !neg {
                    return fmt::Display::fmt(&magnitude, f);
                }
                if magnitude <= SDDigit::MAX as DDigit {
                    return fmt::Display::fmt(&-(magnitude as SDDigit), f);
                }
            }
            _ => {}
        }
        let string = self.to_string_base(DEC);
        if f.width().is_none() && !f.sign_plus() {
            return f.write_str(&string);
        }
        if let Some(digits) = string.strip_prefix('-') {
            f.pad_integral(false, "", digits)
        } else {
            f.pad_integral(true, "", &string)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::qdigit::get_uniform_sqdigit_die;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{SDDigit, SDigit, SQDigit};
    use alloc::format;
    use alloc::string::ToString;

    #[test]
    fn test_display_zero() {
        let arbi = Arbi::zero();
        assert_eq!(format!("{}", arbi), "0");
    }

    #[test]
    fn test_display_positive() {
        let arbi = Arbi::from(1234);
        assert_eq!(format!("{}", arbi), "1234");
    }

    #[test]
    fn test_display_negative() {
        let arbi = Arbi::from(-1234);
        assert_eq!(format!("{}", arbi), "-1234");
    }

    #[test]
    fn formatting_parameters_match_primitive_integers() {
        let (mut rng, _) = get_seedable_rng();
        let die_s = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let die_m = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        macro_rules! check {
            ($value:expr) => {{
                let v = $value;
                let a = Arbi::from(v);
                assert_eq!(format!("{}", a), format!("{}", v));
                assert_eq!(format!("{:+}", a), format!("{:+}", v));
                assert_eq!(format!("{:5}", a), format!("{:5}", v));
                assert_eq!(format!("{:50}", a), format!("{:50}", v));
                assert_eq!(format!("{:<50}", a), format!("{:<50}", v));
                assert_eq!(format!("{:*^+50}", a), format!("{:*^+50}", v));
                assert_eq!(format!("{:050}", a), format!("{:050}", v));
                assert_eq!(format!("{:+050}", a), format!("{:+050}", v));
                assert_eq!(format!("{:#}", a), format!("{:#}", v));
                assert_eq!(format!("{:.3}", a), format!("{:.3}", v));
                assert_eq!(format!("{:#050.3}", a), format!("{:#050.3}", v));
            }};
        }

        check!(0);
        check!(Digit::MAX);
        check!(-(Digit::MAX as SDDigit));
        check!(Digit::MAX as DDigit + 1);
        check!(-(Digit::MAX as SDDigit) - 1);
        check!(DDigit::MAX);
        check!(SDDigit::MAX);
        check!(SDDigit::MIN);
        for _ in 0..20000 {
            check!(die_s.sample(&mut rng));
            check!(die_m.sample(&mut rng));
        }

        // Big integers
        let digits = "1234567890".repeat(8);
        let pos = Arbi::from_str_radix(&digits, 10).unwrap();
        let neg = -&pos;
        assert_eq!(format!("{}", pos), digits);
        assert_eq!(format!("{}", neg), format!("-{}", digits));
        assert_eq!(format!("{:+}", pos), format!("+{}", digits));
        assert_eq!(format!("{:5}", neg), format!("-{}", digits));
        assert_eq!(format!("{:84}", pos), format!("    {}", digits));
        assert_eq!(format!("{:<84}", neg), format!("-{}   ", digits));
        assert_eq!(format!("{:084}", neg), format!("-000{}", digits));
        assert_eq!(format!("{:#}", neg), format!("-{}", digits));
        assert_eq!(format!("{:.3}", pos), digits);
        assert_eq!(format!("{:#84.3}", pos), format!("    {}", digits));
        assert_eq!(pos.to_string(), digits);
        assert_eq!(neg.to_string(), format!("-{}", digits));
    }

    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();

        let die_s = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let die_m = get_uniform_die(SDDigit::MIN, SDDigit::MAX);
        let die_l = get_uniform_sqdigit_die(SQDigit::MIN, SQDigit::MAX);

        for i in i16::MIN..i16::MAX {
            let rs = die_s.sample(&mut rng);
            let rm = die_m.sample(&mut rng);
            let rl = die_l.sample(&mut rng);

            assert_eq!(format!("{}", Arbi::from(rs)), rs.to_string());
            assert_eq!(format!("{}", Arbi::from(rm)), rm.to_string());
            assert_eq!(format!("{}", Arbi::from(rl)), rl.to_string());

            assert_eq!(format!("{}", Arbi::from(i)), i.to_string());
        }
    }
}
