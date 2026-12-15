use crate::Arbi;

impl Arbi {
    /// Return the inverse of `self` modulo `modulus`, if it exists. Otherwise,
    /// return `None`.
    ///
    /// Mathematically, if the inverse exists, the return value, \\( r \\),
    /// will be such that \\( 0 \leq r \lt |\text{modulus}| \\) (\\( 0 \\)
    /// only if \\( |\text{modulus}| = 1 \\)).
    ///
    /// # Panic
    /// Panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let (a, ma) = (Arbi::from(3), Arbi::from(-3));
    /// let (b, mb) = (Arbi::from(11), Arbi::from(-11));
    ///
    /// let i = a.invert_ref(&b).unwrap();
    /// assert_eq!(i, 4);
    ///
    /// let i = ma.invert_ref(&b).unwrap();
    /// assert_eq!(i, 7);
    ///
    /// let i = a.invert_ref(&mb).unwrap();
    /// assert_eq!(i, 4);
    ///
    /// let i = ma.invert_ref(&mb).unwrap();
    /// assert_eq!(i, 7);
    ///
    /// assert_eq!(a.invert_ref(&Arbi::one()).unwrap(), 0);
    /// assert_eq!(a.invert_ref(&Arbi::neg_one()).unwrap(), 0);
    ///
    /// assert_eq!(Arbi::zero().invert_ref(&a), None);
    /// assert_eq!(Arbi::zero().invert_ref(&ma), None);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(7).invert_ref(&Arbi::zero());
    /// ```
    pub fn invert_ref(&self, modulus: &Self) -> Option<Self> {
        assert!(!modulus.is_zero(), "modulus cannot be zero");
        if modulus.size() == 1 && modulus.vec[0] == 1 {
            // Modulus is -1 or 1
            return Some(Self::zero());
        }
        let n = modulus.abs_ref();
        let b = self.rem_euclid_ref(&n);
        Self::invert_double_digit(b, &n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    #[cfg(not(target_pointer_width = "64"))]
    use crate::SQDigit;
    use crate::{SDDigit, SDigit};
    use alloc::vec::Vec;

    pub fn gcdext(a: i128, b: i128) -> (i128, i128, i128) {
        if a == 0 && b == 0 {
            return (0, 0, 0);
        }
        let (mut old_r, mut r) = (a, b);
        let (mut old_s, mut s) = (1, 0);
        let (mut old_t, mut t) = (0, 1);
        while r != 0 {
            let quotient = old_r / r;
            old_r -= quotient * r;
            core::mem::swap(&mut old_r, &mut r);
            old_s -= quotient * s;
            core::mem::swap(&mut old_s, &mut s);
            old_t -= quotient * t;
            core::mem::swap(&mut old_t, &mut t);
        }
        if old_r < 0 {
            (-old_r, -old_s, -old_t)
        } else {
            (old_r, old_s, old_t)
        }
    }

    pub fn modinv(a: i128, m: i128) -> Option<i128> {
        if m == 0 {
            panic!("modulus cannot be zero");
        }
        let (gcd, s, _) = gcdext(a, m);
        if gcd != 1 {
            return None;
        }
        // Ensure result is in range [0, abs(m))
        let abs_m = m.abs();
        let mut result = s % abs_m;
        if result < 0 {
            result += abs_m;
        }
        Some(result)
    }

    #[test]
    #[should_panic = "modulus cannot be zero"]
    fn zero_modulus_panics() {
        Arbi::from(1).invert_ref(&Arbi::from(0));
    }

    #[test]
    #[should_panic = "modulus cannot be zero"]
    fn zero_modulus_panics_reference() {
        modinv(1, 0);
    }

    #[test]
    fn one_modulus() {
        assert_eq!(Arbi::from(12345).invert_ref(&Arbi::one()).unwrap(), 0);
        assert_eq!(Arbi::from(-12345).invert_ref(&Arbi::one()).unwrap(), 0);
        assert_eq!(Arbi::from(12345).invert_ref(&Arbi::neg_one()).unwrap(), 0);
        assert_eq!(Arbi::from(-12345).invert_ref(&Arbi::neg_one()).unwrap(), 0);
        assert_eq!(Arbi::zero().invert_ref(&Arbi::one()).unwrap(), 0);
        assert_eq!(Arbi::zero().invert_ref(&Arbi::neg_one()).unwrap(), 0);
    }

    #[test]
    fn one_modulus_reference() {
        assert_eq!(modinv(12345, 1).unwrap(), 0);
        assert_eq!(modinv(-12345, 1).unwrap(), 0);
        assert_eq!(modinv(12345, -1).unwrap(), 0);
        assert_eq!(modinv(-12345, -1).unwrap(), 0);
        assert_eq!(modinv(0, 1).unwrap(), 0);
        assert_eq!(modinv(0, -1).unwrap(), 0);
    }

    #[test]
    #[allow(clippy::unnecessary_cast)] // needed when Digit is 32 bits
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();
        let small = get_uniform_die(i8::MIN, i8::MAX);
        let sd = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let sdd = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        #[cfg(not(target_pointer_width = "64"))]
        let sqd = get_uniform_die(SQDigit::MIN, SQDigit::MAX);

        let num_samples = 5000_usize;
        let mut samples: Vec<(i128, i128)> =
            Vec::with_capacity(num_samples * 3);

        for _ in 0..num_samples {
            // (i32, i32)
            let a = sd.sample(&mut rng) as i128;
            let m = sd.sample(&mut rng) as i128;
            if m != 0 {
                samples.push((a, m))
            };
            // (i64, i64)
            let a = sdd.sample(&mut rng) as i128;
            let m = sdd.sample(&mut rng) as i128;
            if m != 0 {
                samples.push((a, m))
            };
            // (i32, i64)
            let a = sd.sample(&mut rng) as i128;
            let m = sdd.sample(&mut rng) as i128;
            if m != 0 {
                samples.push((a, m))
            };
            // (i8, i8)
            let a = small.sample(&mut rng) as i128;
            let m = small.sample(&mut rng) as i128;
            if m != 0 {
                samples.push((a, m))
            };
            // (i8, i64)
            let a = small.sample(&mut rng) as i128;
            let m = sdd.sample(&mut rng) as i128;
            if m != 0 {
                samples.push((a, m))
            };
            // (i64, i8)
            let a = sdd.sample(&mut rng) as i128;
            let m = small.sample(&mut rng) as i128;
            if m != 0 {
                samples.push((a, m))
            };
            #[cfg(not(target_pointer_width = "64"))]
            {
                // (i128, i128)
                let a = sqd.sample(&mut rng) as i128;
                let m = sqd.sample(&mut rng) as i128;
                if m != 0 {
                    samples.push((a, m))
                };
                // (i32, i128)
                let a = sd.sample(&mut rng) as i128;
                let m = sqd.sample(&mut rng) as i128;
                if m != 0 {
                    samples.push((a, m))
                };
                // (i128, i32)
                let a = sqd.sample(&mut rng) as i128;
                let m = sd.sample(&mut rng) as i128;
                if m != 0 {
                    samples.push((a, m))
                };
            }
        }

        for (a, m) in samples {
            let arbi_a = Arbi::from(a);
            let arbi_m = Arbi::from(m);
            assert_eq!(
                arbi_a.invert_ref(&arbi_m).unwrap_or(Arbi::neg_one()),
                modinv(a, m).unwrap_or(-1)
            );
        }
    }

    fn check(a: &Arbi, m: &Arbi) {
        let abs_m = m.abs_ref();
        match a.invert_ref(m) {
            Some(inverse) => {
                assert!(!inverse.is_negative() && inverse < abs_m);
                let product = (a * &inverse).rem_euclid_ref(&abs_m);
                if abs_m == 1 {
                    assert_eq!(inverse, 0);
                } else {
                    assert_eq!(product, 1, "a = {}, m = {}", a, m);
                }
            }
            None => {
                assert_ne!(a.gcd_ref(m), 1, "a = {}, m = {}", a, m);
            }
        }
    }

    fn check_signs(a: &Arbi, m: &Arbi) {
        if m.is_zero() {
            return;
        }
        let (ma, mm) = (a.negate_ref(), m.negate_ref());
        check(a, m);
        check(&ma, m);
        check(a, &mm);
        check(&ma, &mm);
    }

    #[test]
    fn random_sizes() {
        use crate::util::test::random_arbi;
        use crate::Digit;
        let bits = Digit::BITS as usize;
        let sizes = [
            1,
            bits - 1,
            bits,
            bits + 1,
            2 * bits - 1,
            2 * bits,
            2 * bits + 1,
            3 * bits,
            3 * bits + 9,
            4 * bits,
            7 * bits + 5,
            16 * bits,
            33 * bits + 1,
            100 * bits,
        ];
        for &size_a in &sizes {
            for &size_m in &sizes {
                for _ in 0..40 {
                    let a = random_arbi(size_a);
                    let m = random_arbi(size_m);
                    check_signs(&a, &m);
                    check_signs(&a, &(m.clone() | Arbi::one()));
                    check_signs(&a, &(Arbi::one() << size_m));
                }
            }
        }
    }

    #[test]
    fn common_factors() {
        use crate::util::test::random_arbi;
        use crate::Digit;
        let bits = Digit::BITS as usize;
        for &size in &[bits, 2 * bits, 3 * bits + 3, 20 * bits] {
            for &size_g in &[2, bits / 2, bits, 2 * bits + 1] {
                for _ in 0..40 {
                    let g = random_arbi(size_g);
                    let a = random_arbi(size) * &g;
                    let m = random_arbi(size) * &g;
                    check_signs(&a, &m);
                }
            }
        }
    }

    #[test]
    fn near_the_modulus_and_near_powers_of_the_base() {
        use crate::util::test::random_arbi;
        use crate::Digit;
        let bits = Digit::BITS as usize;
        for &size in &[bits, 2 * bits, 3 * bits, 5 * bits, 40 * bits] {
            let power: Arbi = Arbi::one() << size;
            for m in [&power - 1, &power + 1, &power - 3, &power + 3] {
                for _ in 0..20 {
                    check_signs(&random_arbi(size), &m);
                }
                for d in 1..20 {
                    check_signs(&(&m - d), &m);
                    check_signs(&(&m + d), &m);
                    check_signs(&Arbi::from(d), &m);
                }
                check_signs(&Arbi::zero(), &m);
                check_signs(&m, &m);
            }
            for _ in 0..20 {
                let m = random_arbi(size) | Arbi::one();
                for d in 1..20 {
                    check_signs(&(&m - d), &m);
                    check_signs(&((&m >> 1usize) + d), &m);
                }
            }
        }
    }

    #[test]
    fn long_operands() {
        use crate::util::test::random_arbi;
        for &(size_a, size_m) in
            &[(20000, 20000), (5000, 30000), (30000, 5000), (60000, 60001)]
        {
            for _ in 0..3 {
                let a = random_arbi(size_a);
                let m = random_arbi(size_m) | Arbi::one();
                check_signs(&a, &m);
            }
        }
    }
}
