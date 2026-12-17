use crate::{Arbi, BitCount, Digit};

/// Leading magnitude bits kept prior to rounding.
const KEPT_BITS: u32 = u64::BITS;

impl Arbi {
    /// See MCA section 3.1.9 (Rounding).
    /// "Assume we want to correctly round a real number, whose binary expansion
    /// is 2^e 0.1 b_2 ... b_n b_{n+1} ..., to n bits. It is enough to know the
    /// values of r = b_{n+1} — called the round bit — and that of the sticky
    /// bit s, which is 0 when b_{n+2}b_{n+3}... is identically zero, and 1
    /// otherwise. Table 3.1 shows how to correctly round given r, s, and the
    /// given rounding mode."
    ///
    /// Return `(m, e)` such that rounding \\( m \\cdot 2^{e} \\) to a
    /// precision <= `KEPT_BITS - 2` bits yields identical output to
    /// rounding \\( |self| \\).
    #[allow(clippy::unnecessary_cast)]
    fn leading_bits_with_sticky(&self) -> (u64, BitCount) {
        debug_assert!(!self.is_zero());

        let bits = self.size_bits();
        if bits <= KEPT_BITS as BitCount {
            let mut m: u64 = 0;
            for (k, &digit) in self.vec.iter().enumerate() {
                m |= (digit as u64) << (k as u32 * Digit::BITS);
            }
            return (m, 0);
        }

        // Bits [e, e + 64) of the magnitude are kept. Bit e is bit `offset`
        // of digit `index`.
        let e = bits - KEPT_BITS as BitCount;
        let index = (e / Digit::BITS as BitCount) as usize;
        let offset = (e % Digit::BITS as BitCount) as u32;

        // The digits from `index` up hold `offset + 64 < 128` bits.
        let mut window: u128 = 0;
        for (k, &digit) in self.vec[index..].iter().enumerate() {
            window |= (digit as u128) << (k as u32 * Digit::BITS);
        }

        let discarded = window & ((1_u128 << offset) - 1);
        let sticky =
            discarded != 0 || self.vec[..index].iter().any(|&digit| digit != 0);

        (((window >> offset) as u64) | u64::from(sticky), e)
    }

    /// Convert this integer to a floating-point value.
    ///
    /// The semantics of this function are consistent with [Rust's built-in
    /// behavior for casting from an integer to a float](
    /// https://doc.rust-lang.org/reference/expressions/operator-expr.html#type-cast-expressions).
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Pow};
    ///
    /// let a = Arbi::from(-987654321);
    /// assert_eq!(a.to_f64(), -987654321.0);
    ///
    /// let b = Arbi::from(u128::MAX - 12345);
    /// assert_eq!(b.to_f64(), (u128::MAX - 12345) as f64);
    ///
    /// let c = Arbi::from(1_u64 << 32);
    /// assert_ne!((&c).pow(31_usize).to_f64(), f64::INFINITY);
    /// assert_eq!((&c).pow(32_usize).to_f64(), f64::INFINITY);
    /// ```
    ///
    /// ## Complexity
    /// \\( O(1) \\)
    pub fn to_f64(&self) -> f64 {
        // 2^{MAX_EXP} (not an f64), least pow of 2 that rounds to infinity
        const MAX_EXP: BitCount = f64::MAX_EXP as BitCount;

        let magnitude =
            if let Some(Ok(small)) = self.vec.as_inline().map(u64::try_from) {
                small as f64
            } else if self.is_zero() {
                0.0
            } else if self.size_bits() > MAX_EXP {
                // At least 2^{MAX_EXP}
                f64::INFINITY
            } else {
                let (m, e) = self.leading_bits_with_sticky();
                // 2^{e}, 0 <= e <= MAX_EXP - 64
                let scale = f64::from_bits((e as u64 + 1023) << 52);
                // product exact unless equal to 2^{MAX_EXP}, which evaluates to
                // infinity, as needed.
                (m as f64) * scale
            };

        if self.is_negative() {
            -magnitude
        } else {
            magnitude
        }
    }

    /// Convert this integer to a floating-point value.
    ///
    /// The semantics of this function are consistent with [Rust's built-in
    /// behavior for casting from an integer to a float](
    /// https://doc.rust-lang.org/reference/expressions/operator-expr.html#type-cast-expressions).
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-987654321);
    /// assert_eq!(a.to_f32(), -987654321_i32 as f32);
    ///
    /// let b = Arbi::from(u128::MAX);
    /// assert_eq!(b.to_f32(), f32::INFINITY);
    /// assert_eq!(b.to_f32(), u128::MAX as f32);
    /// ```
    ///
    /// ## Complexity
    /// \\( O(1) \\)
    pub fn to_f32(&self) -> f32 {
        // 2^{MAX_EXP} (not an f32), least pow of 2 that rounds to infinity
        const MAX_EXP: BitCount = f32::MAX_EXP as BitCount;

        let magnitude = if self.is_zero() {
            0.0
        } else if self.size_bits() > MAX_EXP {
            // At least 2^{MAX_EXP}
            f32::INFINITY
        } else {
            let (m, e) = self.leading_bits_with_sticky();
            // 2^{e}, 0 <= e <= MAX_EXP - 64
            let scale = f32::from_bits((e as u32 + 127) << 23);
            // product exact unless equal to 2^{MAX_EXP}, which evaluates to
            // infinity, as needed.
            (m as f32) * scale
        };

        if self.is_negative() {
            -magnitude
        } else {
            magnitude
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::test::float::*;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::util::test::{random_arbi, Rng};
    use crate::{DDigit, SDDigit};
    use alloc::vec;
    use alloc::vec::Vec;

    fn assert_correctly_rounded(x: &Arbi, r: f64, ulp_bits: u32) {
        assert!(x.is_positive());
        assert!(r.is_finite() && r >= 1.0, "{} -> {}", x, r);

        let step = 1_u64 << ulp_bits;
        let below = f64::from_bits(r.to_bits() - step);
        let above = f64::from_bits(r.to_bits() + step);

        let distance = |f: f64| -> Arbi { (x - Arbi::from(f)).abs() };
        let d = distance(r);
        if r.fract() != 0.0 || below.fract() != 0.0 || above.fract() != 0.0 {
            assert_eq!(d, 0, "{} -> {}", x, r);
            return;
        }
        let is_even = (r.to_bits() >> ulp_bits) & 1 == 0;
        for neighbor in [below, above] {
            if neighbor.is_infinite() {
                let two_max: Arbi = Arbi::from(r) + Arbi::from(r - below);
                let dn = (&two_max - x).abs();
                assert!(d < dn, "{} -> {}", x, r);
                continue;
            }
            let dn = distance(neighbor);
            assert!(d <= dn, "{} -> {} (closer: {})", x, r, neighbor);
            if d == dn {
                assert!(is_even, "{} -> {} (tie not to even)", x, r);
            }
        }
    }

    fn check(x: &Arbi) {
        let magnitude = x.clone().abs();
        let (r64, r32) = (x.to_f64(), x.to_f32());

        assert_eq!(r64, -(-x).to_f64());
        assert_eq!(r32, -(-x).to_f32());
        assert_eq!(r64.is_sign_negative(), x.is_negative());
        assert_eq!(r32.is_sign_negative(), x.is_negative());

        if x.is_zero() {
            assert_eq!(r64, 0.0);
            assert_eq!(r32, 0.0);
            return;
        }

        let limit64: Arbi =
            Arbi::from(f64::MAX) + (Arbi::one() << (1023 - 53_u32));
        if magnitude >= limit64 {
            assert!(r64.is_infinite(), "{}", x);
        } else {
            assert_correctly_rounded(&magnitude, r64.abs(), 0);
        }
        let limit32: Arbi =
            Arbi::from(f64::from(f32::MAX)) + (Arbi::one() << (127 - 24_u32));
        if magnitude >= limit32 {
            assert!(r32.is_infinite(), "{}", x);
        } else {
            assert_correctly_rounded(&magnitude, f64::from(r32.abs()), 29);
        }

        if let Some(v) = x.checked_to_i128() {
            assert_eq!(r64, v as f64, "{}", x);
            assert_eq!(r32, v as f32, "{}", x);
        }
        if let Some(v) = x.checked_to_u128() {
            assert_eq!(r64, v as f64, "{}", x);
            assert_eq!(r32, v as f32, "{}", x);
        }
    }

    fn rounding_boundaries() -> Vec<Arbi> {
        let (mut rng, _) = get_seedable_rng();
        let mut values = vec![];
        for p in [24_u32, 53] {
            for _ in 0..40 {
                let top = 1_u64 << (p - 1);
                let k = top | (rng.gen::<u64>() & (top - 1));
                for k in [top, k, 2 * top - 1] {
                    let halfway = Arbi::from(2 * (k as u128) + 1);
                    for j in [0_u32, 1, 9, 10, 11, 39, 40, 41, 63, 64, 65] {
                        let shifted: Arbi = &halfway << j;
                        for delta in -1..=1_i32 {
                            values.push(&shifted + delta);
                        }
                    }
                    let j = rng.gen_range(66..900_u32);
                    let shifted: Arbi = &halfway << j;
                    for delta in -1..=1_i32 {
                        values.push(&shifted + delta);
                    }
                }
            }
        }
        values
    }

    #[test]
    fn correctly_rounded_at_boundaries() {
        for x in rounding_boundaries() {
            check(&x);
        }
        for bits in 0..=140_u32 {
            let power = Arbi::one() << bits;
            for delta in -2..=2_i32 {
                check(&(&power + delta));
            }
        }
    }

    #[test]
    fn correctly_rounded_random() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..20000 {
            let x = random_arbi(rng.gen_range(0..=1100));
            check(&x);
            check(&-x);
        }
        for _ in 0..5000 {
            let high = random_arbi(rng.gen_range(1..=70));
            let shift: u32 = rng.gen_range(0..1000);
            let x: Arbi = (high << shift) + rng.gen_range(0..=1_u32);
            check(&x);
        }
    }

    #[test]
    fn at_most_128_bits_matches_the_casts() {
        let (mut rng, _) = get_seedable_rng();
        for bits in 0..=128_usize {
            let ones: Arbi = (Arbi::one() << bits) - Arbi::one();
            let randoms =
                (0..400).map(|_| random_arbi(rng.gen_range(0..=bits)));
            for x in core::iter::once(ones).chain(randoms) {
                let v = x.checked_to_u128().unwrap();
                assert_eq!(x.to_f64(), v as f64, "{}", x);
                assert_eq!(x.to_f32(), v as f32, "{}", x);

                let x = -x;
                assert_eq!(x.to_f64(), -(v as f64), "{}", x);
                assert_eq!(x.to_f32(), -(v as f32), "{}", x);
            }
        }

        // Was off by one unit in the last place
        let v: u128 = 49451379930527690394;
        assert_eq!(Arbi::from(v).to_f64(), v as f64);
        assert_eq!(Arbi::from(v).to_f64(), 4.945137993052769e19);
    }

    #[test]
    fn powers_of_two_are_exact() {
        for k in 0..1024_u64 {
            let x = Arbi::one() << k;
            assert_eq!(x.to_f64(), f64::from_bits((k + 1023) << 52), "{}", k);
            if k < 128 {
                let expected = f32::from_bits((k as u32 + 127) << 23);
                assert_eq!(x.to_f32(), expected, "{}", k);
            } else {
                assert_eq!(x.to_f32(), f32::INFINITY, "{}", k);
            }
        }
    }

    #[test]
    fn overflow_thresholds() {
        // The least integer that rounds to infinity is
        // 2^{MAX_EXP} - 2^{MAX_EXP - MANTISSA_DIGITS - 1}.
        let first_infinite: Arbi =
            (Arbi::one() << 1024_u32) - (Arbi::one() << (1024 - 53 - 1_u32));
        let last_finite: Arbi = &first_infinite - Arbi::one();
        assert_eq!(first_infinite.to_f64(), f64::INFINITY);
        assert_eq!(last_finite.to_f64(), f64::MAX);
        assert_eq!((-&first_infinite).to_f64(), f64::NEG_INFINITY);
        assert_eq!((-&last_finite).to_f64(), f64::MIN);
        assert_eq!(Arbi::from(f64::MAX).to_f64(), f64::MAX);
        assert_eq!((Arbi::one() << 100_000_u32).to_f64(), f64::INFINITY);

        let first_infinite: Arbi =
            (Arbi::one() << 128_u32) - (Arbi::one() << (128 - 24 - 1_u32));
        let last_finite: Arbi = &first_infinite - Arbi::one();
        assert_eq!(first_infinite.to_f32(), f32::INFINITY);
        assert_eq!(last_finite.to_f32(), f32::MAX);
        assert_eq!((-&first_infinite).to_f32(), f32::NEG_INFINITY);
        assert_eq!((-&last_finite).to_f32(), f32::MIN);
        assert_eq!(Arbi::from(f64::from(f32::MAX)).to_f32(), f32::MAX);
        assert_eq!((Arbi::one() << 100_000_u32).to_f32(), f32::INFINITY);
    }

    #[test]
    fn rounding_to_f32_through_f64_would_differ() {
        let differing = rounding_boundaries()
            .iter()
            .filter(|x| x.to_f32().is_finite())
            .filter(|x| x.to_f64() as f32 != x.to_f32())
            .count();
        assert!(differing > 0);
    }

    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_0 = get_uniform_die(MAX_INT_NEG, MAX_INT);
        let die_1 = get_uniform_die(-100.0, 100.0);
        let die_2 = get_uniform_die(DBL_MAX_INT, u64::MAX);
        // let die_3 = get_uniform_die(SQDigit::MIN, SQDigit::MAX);
        let die_4 = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        for _ in 0..i16::MAX {
            let mut random_double: f64;
            let mut int_val: i64;

            // let qval: SQDigit;

            random_double = die_0.sample(&mut rng);
            int_val = random_double as i64;
            assert_eq!(Arbi::from(random_double).to_f64(), int_val as f64);

            random_double = die_1.sample(&mut rng);
            int_val = random_double as i64;
            assert_eq!(Arbi::from(random_double).to_f64(), int_val as f64);

            let uint_val: u64 = die_2.sample(&mut rng);
            assert_eq!(Arbi::from(uint_val).to_f64(), uint_val as f64);

            // qval = die_3.sample(&mut rng);
            // assert_double_eq(Arbi::from(qval).to_f64(), qval as f64);

            let sval: SDDigit = die_4.sample(&mut rng);
            assert_double_eq(Arbi::from(sval).to_f64(), sval as f64);
        }
    }

    fn test_db<U>(arb: &Arbi, exp: U)
    where
        U: Into<f64>,
    {
        let arb_as_f64: f64 = arb.to_f64();
        let exp_as_f64: f64 = exp.into();

        assert_eq!(
            arb_as_f64, exp_as_f64,
            "Values are not equal: {} and {}",
            arb_as_f64, exp_as_f64
        );
    }

    #[test]
    fn misc() {
        test_db(&Arbi::from(-1.0), -1.0);
        test_db(&Arbi::from(1.0), 1.0);
        test_db(&Arbi::from(-987654321.0), -987654321.0);
        test_db(&Arbi::from(987654321.0), 987654321.0);
    }

    #[test]
    fn f64_special_values() {
        test_db(&Arbi::from(ZERO), ZERO);
        test_db(&Arbi::from(MAX_INT), MAX_INT);
        test_db(&Arbi::from(MAX_INT_NEG), MAX_INT_NEG);
        test_db(&Arbi::from(MIN_DOUBLE), 0.0);
        test_db(&Arbi::from(LOWEST_DOUBLE), LOWEST_DOUBLE);
        test_db(&Arbi::from(SUBNORMAL_DOUBLE), 0.0);
        test_db(&Arbi::from(MAX_DOUBLE), MAX_DOUBLE);
    }

    #[test]
    fn digit_types_max_and_min() {
        test_db(&Arbi::from(Digit::MAX), Digit::MAX as f64);
        test_db(&Arbi::from(DDigit::MAX), DDigit::MAX as f64);
        // test_db(&Arbi::from(QDigit::MAX), QDigit::MAX as f64);
        // test_db(&Arbi::from(SQDigit::MIN), SQDigit::MIN as f64);
    }

    #[test]
    fn max_double() {
        let max_double = Arbi::from(MAX_DOUBLE);

        test_db(&max_double, MAX_DOUBLE);
        test_db(&(&max_double + &Arbi::one()), MAX_DOUBLE + 1.0);
        test_db(
            &(&max_double * &Arbi::from(987654321.0)),
            MAX_DOUBLE * 987654321.0,
        );
        test_db(&(&max_double * &max_double), MAX_DOUBLE * MAX_DOUBLE);
        test_db(&(&max_double * &max_double), INF);
        test_db(&(&max_double * &(-&max_double)), f32::NEG_INFINITY);
    }

    #[test]
    fn test_inf() {
        use crate::Pow;

        assert_ne!(
            (Arbi::one() << Digit::BITS).pow(31_usize).to_f64(),
            // 4.185580496821357e+298
            Arbi::from_str_radix(
                "41855804968213570000000000000000000000000000000000000000000000\
                 00000000000000000000000000000000000000000000000000000000000000\
                 00000000000000000000000000000000000000000000000000000000000000\
                 00000000000000000000000000000000000000000000000000000000000000\
                 000000000000000000000000000000000000000000000000000\
                ", 10).unwrap());
        assert_eq!(
            (Arbi::one() << Digit::BITS).pow(32_usize).to_f64(),
            f64::INFINITY
        );
    }
}
