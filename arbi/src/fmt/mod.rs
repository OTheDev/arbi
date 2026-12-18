use crate::{base::Base, Arbi, DDigit, Digit};
use core::fmt;

mod binary;
mod display;
mod exp;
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
        if !self.is_negative() {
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
    use crate::{Arbi, Base, DDigit, Digit};
    use alloc::format;
    use core::fmt;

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

    /// Formats with `Arbi::fmt_base()` in a base that `core::fmt` has no trait
    /// for.
    struct InBase<'a>(&'a Arbi, u8, bool);

    impl fmt::Display for InBase<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            self.0.fmt_base(f, Base::new(self.1).unwrap(), "0?", self.2)
        }
    }

    #[test]
    fn pow2_bases_without_a_core_fmt_trait() {
        // 228 = 0b11_10_01_00
        let a = Arbi::from(228);
        assert_eq!(format!("{}", InBase(&a, 4, true)), "3210");
        assert_eq!(format!("{:#}", InBase(&a, 4, false)), "0?3210");
        assert_eq!(format!("{:#9}", InBase(&a, 4, true)), "   0?3210");
        assert_eq!(format!("{:#09}", InBase(&a, 4, true)), "0?0003210");
        assert_eq!(format!("{:+}", InBase(&a, 4, true)), "+3210");
        assert_eq!(format!("{:7}", InBase(&-&a, 4, true)), "  -3210");
        assert_eq!(format!("{:#}", InBase(&-&a, 4, true)), "-0?3210");

        // 31 * 32 + 10
        let b = Arbi::from(1002);
        assert_eq!(format!("{}", InBase(&b, 32, true)), "va");
        assert_eq!(format!("{}", InBase(&b, 32, false)), "VA");
        assert_eq!(format!("{}", InBase(&-&b, 32, false)), "-VA");

        assert_eq!(format!("{}", InBase(&Arbi::zero(), 4, true)), "0");
        assert_eq!(format!("{}", InBase(&Arbi::zero(), 32, true)), "0");
        assert_eq!(
            format!("{}", InBase(&Arbi::from(DDigit::MAX), 4, true)),
            "3".repeat(Digit::BITS as usize)
        );
    }

    #[test]
    fn pow2_bases_with_more_than_two_digits() {
        let (mut rng, _) = get_seedable_rng();
        let die_dd = get_uniform_die(1, DDigit::MAX);

        // A multiple of 4 and 3, so that the shift appends whole base digits
        // in every base, and large enough for the value to exceed two digits.
        const SHIFT: u32 = 132;
        const _: () = assert!(SHIFT >= 2 * Digit::BITS);

        macro_rules! check {
            ($a:expr, $v:expr, $zeros:expr, $(($spec:literal, $prefix:literal)),*) => {
                $(
                    let digits = format!(concat!("{:", $spec), $v) + &"0".repeat($zeros);
                    assert_eq!(
                        format!(concat!("{:#", $spec), $a),
                        format!(concat!($prefix, "{}"), digits)
                    );
                    assert_eq!(
                        format!(concat!("{:#", $spec), -&$a),
                        format!(concat!("-", $prefix, "{}"), digits)
                    );
                    assert_eq!(format!(concat!("{:", $spec), $a), digits);
                    assert_eq!(
                        format!(concat!("{:+", $spec), $a),
                        format!("+{}", digits)
                    );
                    assert_eq!(
                        format!(concat!("{:>200", $spec), $a),
                        format!("{:>200}", digits)
                    );
                    assert_eq!(
                        format!(concat!("{:0200", $spec), -&$a),
                        format!("-{:0>199}", digits)
                    );
                )*
            };
        }

        for i in 0..2000 {
            let v: DDigit = match i {
                0 => 1,
                1 => DDigit::MAX,
                _ => die_dd.sample(&mut rng),
            };
            let a = Arbi::from(v) << SHIFT;
            assert!(a.size() > 2);
            check!(a, v, SHIFT as usize / 4, ("x}", "0x"), ("X}", "0x"));
            check!(a, v, SHIFT as usize / 3, ("o}", "0o"));
            check!(a, v, SHIFT as usize, ("b}", "0b"));
        }
    }
}
