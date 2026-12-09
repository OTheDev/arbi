/*
Copyright 2025-2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use crate::{base::Base, Arbi, DDigit, Digit};
use core::fmt;

mod binary;
mod display;
mod hex;
mod octal;

impl Arbi {
    /// Helper for the implementations of `core::fmt`'s `LowerHex`, `UpperHex`,
    /// `Octal`, and `Binary` traits.
    ///
    /// `base` must be a power of two.
    fn fmt_base(
        &self,
        f: &mut fmt::Formatter<'_>,
        base: Base,
        prefix: &str,
        lowercase: bool,
    ) -> fmt::Result {
        debug_assert!(base.value().is_power_of_two());
        if !self.neg {
            let value: DDigit = match self.vec[..] {
                [] => 0,
                [lo] => lo as DDigit,
                [lo, hi] => ((hi as DDigit) << Digit::BITS) | (lo as DDigit),
                _ => return self.fmt_base_general(f, base, prefix, lowercase),
            };
            match (base.value(), lowercase) {
                (16, true) => return fmt::LowerHex::fmt(&value, f),
                (16, false) => return fmt::UpperHex::fmt(&value, f),
                (8, _) => return fmt::Octal::fmt(&value, f),
                (2, _) => return fmt::Binary::fmt(&value, f),
                _ => {}
            }
        }
        self.fmt_base_general(f, base, prefix, lowercase)
    }

    fn fmt_base_general(
        &self,
        f: &mut fmt::Formatter<'_>,
        base: Base,
        prefix: &str,
        lowercase: bool,
    ) -> fmt::Result {
        let string = self.to_string_base_pow2(base, lowercase);
        if let Some(s) = string.strip_prefix('-') {
            f.pad_integral(false, prefix, s)
        } else {
            f.pad_integral(true, prefix, &string)
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{Arbi, DDigit, Digit};
    use alloc::format;

    #[test]
    fn pow2_bases_match_primitive_integers() {
        let (mut rng, _) = get_seedable_rng();
        let die_d = get_uniform_die(Digit::MIN, Digit::MAX);
        let die_dd = get_uniform_die(DDigit::MIN, DDigit::MAX);

        macro_rules! check {
            ($value:expr, $($spec:literal),*) => {{
                let v: DDigit = $value;
                let a = Arbi::from(v);
                $(
                    assert_eq!(format!($spec, a), format!($spec, v));
                    if v != 0 {
                        assert_eq!(
                            format!($spec, -&a),
                            format!(concat!("-", $spec), v)
                        );
                    }
                )*
            }};
        }
        macro_rules! check_all {
            ($value:expr) => {{
                check!($value, "{:x}", "{:X}", "{:o}", "{:b}");
                check!($value, "{:#x}", "{:#X}", "{:#o}", "{:#b}");
            }};
        }
        macro_rules! check_padded {
            ($value:expr, $($spec:literal),*) => {{
                let v: DDigit = $value;
                let a = Arbi::from(v);
                $(assert_eq!(format!($spec, a), format!($spec, v));)*
            }};
        }

        for v in [
            0,
            1,
            Digit::MAX as DDigit,
            Digit::MAX as DDigit + 1,
            DDigit::MAX,
        ] {
            check_all!(v);
        }
        for _ in 0..20000 {
            let d = die_d.sample(&mut rng) as DDigit;
            let dd = die_dd.sample(&mut rng);
            for v in [d, dd] {
                check_all!(v);
                check_padded!(
                    v,
                    "{:140x}",
                    "{:<140X}",
                    "{:#0140x}",
                    "{:+#x}",
                    "{:*^140o}",
                    "{:#0140b}",
                    "{:+140b}",
                    "{:3x}"
                );
            }
        }
    }
}
