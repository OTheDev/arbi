//! Modular addition, subtraction, negation, multiplication, and division.

// TODO: (1) modular context (2) secure, constant-time variants

use crate::Arbi;
use core::cmp::Ordering;

impl Arbi {
    fn is_classical_residue(&self, modulus: &Self) -> bool {
        !self.is_negative() && Self::cmp_abs(self, modulus) == Ordering::Less
    }

    fn assert_nonzero_modulus(modulus: &Self) {
        if modulus.is_zero() {
            panic!("Division by zero: modulus cannot be zero");
        }
    }

    /// Return `(self + other)` modulo `modulus`.
    ///
    /// The result, \\( r \\), is such that
    /// \\( 0 \leq r \lt |\text{modulus}| \\). That is, \\( r \\) is the
    /// remainder of the Euclidean division of
    /// \\( \text{self} + \text{other} \\) by `modulus`.
    ///
    /// Operands `self` and `other` may be any integer. If both are already in
    /// \\( [0, |\text{modulus}|) \\), no division is performed.
    ///
    /// # Panics
    /// This function panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (a, b, m) = (Arbi::from(5), Arbi::from(6), Arbi::from(7));
    /// assert_eq!(a.addmod_ref(&b, &m), 4);
    ///
    /// // Operands need not be reduced, and the result is in [0, |modulus|).
    /// let (a, b, m) = (Arbi::from(-20), Arbi::from(3), Arbi::from(-7));
    /// // -17 = 3 * (-7) + 4
    /// assert_eq!(a.addmod_ref(&b, &m), 4);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).addmod_ref(&Arbi::from(3), &Arbi::zero());
    /// ```
    pub fn addmod_ref(&self, other: &Self, modulus: &Self) -> Self {
        Self::assert_nonzero_modulus(modulus);
        let mut r = self + other;
        if !self.is_classical_residue(modulus)
            || !other.is_classical_residue(modulus)
        {
            return r.rem_euclid_ref(modulus);
        }
        // See also Algorithm 2.1 ModularAdd of MCA.
        if Self::cmp_abs(&r, modulus) != Ordering::Less {
            if modulus.is_negative() {
                r += modulus;
            } else {
                r -= modulus;
            }
        }
        r
    }

    /// Return `(self - other)` modulo `modulus`.
    ///
    /// The result, \\( r \\), is such that
    /// \\( 0 \leq r \lt |\text{modulus}| \\). That is, \\( r \\) is the
    /// remainder of the Euclidean division of
    /// \\( \text{self} - \text{other} \\) by `modulus`.
    ///
    /// Operands `self` and `other` may be any integer. If both are already in
    /// \\( [0, |\text{modulus}|) \\), no division is performed.
    ///
    /// # Panics
    /// This function panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (a, b, m) = (Arbi::from(2), Arbi::from(6), Arbi::from(7));
    /// assert_eq!(a.submod_ref(&b, &m), 3);
    ///
    /// // Operands need not be reduced, and the result is in [0, |modulus|).
    /// let (a, b, m) = (Arbi::from(-20), Arbi::from(3), Arbi::from(-7));
    /// // -23 = 4 * (-7) + 5
    /// assert_eq!(a.submod_ref(&b, &m), 5);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).submod_ref(&Arbi::from(3), &Arbi::zero());
    /// ```
    pub fn submod_ref(&self, other: &Self, modulus: &Self) -> Self {
        Self::assert_nonzero_modulus(modulus);
        /*
        Assume 0 <= x, y < m. Then
        (a) x >= y ==> 0 <= x - y < m
        (b) x < y  ==> 0 <= x - y + m < m
        */
        let mut r = self - other;
        if !self.is_classical_residue(modulus)
            || !other.is_classical_residue(modulus)
        {
            return r.rem_euclid_ref(modulus);
        }
        if r.is_negative() {
            if modulus.is_negative() {
                r -= modulus;
            } else {
                r += modulus;
            }
        }
        r
    }

    /// Return `-self` modulo `modulus`.
    ///
    /// The result, \\( r \\), is such that
    /// \\( 0 \leq r \lt |\text{modulus}| \\). That is, \\( r \\) is the
    /// remainder of the Euclidean division of \\( -\text{self} \\) by
    /// `modulus`.
    ///
    /// `self` may be any integer. If it is already in
    /// \\( [0, |\text{modulus}|) \\), no division is performed.
    ///
    /// # Panics
    /// This function panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let m = Arbi::from(7);
    /// assert_eq!(Arbi::from(3).negmod_ref(&m), 4);
    /// assert_eq!(Arbi::zero().negmod_ref(&m), 0);
    ///
    /// // `self` need not be reduced, and the result is in [0, |modulus|).
    /// // 20 = (-2) * (-7) + 6
    /// assert_eq!(Arbi::from(-20).negmod_ref(&Arbi::from(-7)), 6);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).negmod_ref(&Arbi::zero());
    /// ```
    pub fn negmod_ref(&self, modulus: &Self) -> Self {
        Self::assert_nonzero_modulus(modulus);
        if self.is_zero() {
            Self::zero()
        } else if self.is_classical_residue(modulus) {
            let mut r = modulus.abs_ref();
            r -= self;
            r
        } else {
            self.negate_ref().rem_euclid_ref(modulus)
        }
    }

    /// Return `(self * other)` modulo `modulus`.
    ///
    /// The result, \\( r \\), is such that
    /// \\( 0 \leq r \lt |\text{modulus}| \\). That is, \\( r \\) is the
    /// remainder of the Euclidean division of
    /// \\( \text{self} \cdot \text{other} \\) by `modulus`.
    ///
    /// Operands `self` and `other` may be any integer.
    ///
    /// # Panics
    /// This function panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (a, b, m) = (Arbi::from(5), Arbi::from(6), Arbi::from(7));
    /// assert_eq!(a.mulmod_ref(&b, &m), 2);
    ///
    /// // Operands need not be reduced, and the result is in [0, |modulus|).
    /// let (a, b, m) = (Arbi::from(-20), Arbi::from(3), Arbi::from(-7));
    /// // -60 = 9 * (-7) + 3
    /// assert_eq!(a.mulmod_ref(&b, &m), 3);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).mulmod_ref(&Arbi::from(3), &Arbi::zero());
    /// ```
    pub fn mulmod_ref(&self, other: &Self, modulus: &Self) -> Self {
        Self::assert_nonzero_modulus(modulus);
        (self * other).rem_euclid_ref(modulus)
    }

    /// Return `self` divided by `other`, modulo `modulus`, provided `other` is
    /// invertible modulo `modulus`. Otherwise, return `None`.
    ///
    /// If it exists, the result, \\( r \\), is the unique integer such that
    /// \\( 0 \leq r \lt |\text{modulus}| \\) and
    /// \\( r \cdot \text{other} \equiv \text{self}
    /// \pmod{\text{modulus}} \\). It is equal to `self` times the inverse of
    /// `other` modulo `modulus` (see [`Arbi::invert_ref()`]).
    ///
    /// Operands `self` and `other` may be any integer.
    ///
    /// # Note
    /// This function does not compute the quotient and remainder of an integer
    /// division. See [`Arbi::divrem_euclid_ref()`].
    ///
    /// # Panics
    /// This function panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (a, b, m) = (Arbi::from(3), Arbi::from(4), Arbi::from(7));
    /// // 6 * 4 = 24 = 3 * 7 + 3
    /// assert_eq!(a.divmod_ref(&b, &m).unwrap(), 6);
    ///
    /// // Operands need not be reduced, and the result is in [0, |modulus|).
    /// let (a, b, m) = (Arbi::from(-20), Arbi::from(3), Arbi::from(-7));
    /// // 5 * 3 = 15, and 15 - (-20) = 35 = (-5) * (-7)
    /// assert_eq!(a.divmod_ref(&b, &m).unwrap(), 5);
    ///
    /// // gcd(9, 15) = 3, so 9 has no inverse modulo 15.
    /// let (b, m) = (Arbi::from(9), Arbi::from(15));
    /// assert_eq!(Arbi::from(1).divmod_ref(&b, &m), None);
    /// // 9x = 6 (mod 15) holds for x = 4, 9, and 14. None of them is returned.
    /// assert_eq!(Arbi::from(6).divmod_ref(&b, &m), None);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).divmod_ref(&Arbi::from(3), &Arbi::zero());
    /// ```
    pub fn divmod_ref(&self, other: &Self, modulus: &Self) -> Option<Self> {
        Self::assert_nonzero_modulus(modulus);
        // MCA (section 2.5): "division a/b mod N is usually computed as 
        // a * (1/b) mod N, thus a modular inverse is followed by a modular
        // multiplication."
        other
            .invert_ref(modulus)
            .map(|inverse| self.mulmod_ref(&inverse, modulus))
    }
}

#[cfg(test)]
mod tests {
    use crate::util::test::{
        get_seedable_rng, get_uniform_die, random_arbi, Distribution, Rng,
    };
    use crate::{Arbi, Digit};
    use alloc::vec::Vec;

    #[test]
    #[should_panic(expected = "modulus cannot be zero")]
    fn addmod_zero_modulus() {
        Arbi::from(1).addmod_ref(&Arbi::from(2), &Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "modulus cannot be zero")]
    fn submod_zero_modulus() {
        Arbi::from(1).submod_ref(&Arbi::from(2), &Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "modulus cannot be zero")]
    fn negmod_zero_modulus() {
        Arbi::from(1).negmod_ref(&Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "modulus cannot be zero")]
    fn mulmod_zero_modulus() {
        Arbi::from(1).mulmod_ref(&Arbi::from(2), &Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "modulus cannot be zero")]
    fn divmod_zero_modulus() {
        Arbi::from(1).divmod_ref(&Arbi::from(2), &Arbi::zero());
    }

    fn assert_matches_i128(a: i64, b: i64, m: i64) {
        let (aw, bw, mw) = (a as i128, b as i128, m as i128);
        let (a, b, m) = (Arbi::from(a), Arbi::from(b), Arbi::from(m));
        assert_eq!(
            a.addmod_ref(&b, &m),
            (aw + bw).rem_euclid(mw),
            "addmod: a = {}, b = {}, m = {}",
            a,
            b,
            m
        );
        assert_eq!(
            a.submod_ref(&b, &m),
            (aw - bw).rem_euclid(mw),
            "submod: a = {}, b = {}, m = {}",
            a,
            b,
            m
        );
        assert_eq!(
            a.negmod_ref(&m),
            (-aw).rem_euclid(mw),
            "negmod: a = {}, m = {}",
            a,
            m
        );
        assert_eq!(
            a.mulmod_ref(&b, &m),
            (aw * bw).rem_euclid(mw),
            "mulmod: a = {}, b = {}, m = {}",
            a,
            b,
            m
        );
    }

    fn assert_matches_exact(x: &Arbi, y: &Arbi, m: &Arbi) {
        assert_eq!(
            x.addmod_ref(y, m),
            (x + y).rem_euclid_ref(m),
            "addmod: x = {}, y = {}, m = {}",
            x,
            y,
            m
        );
        assert_eq!(
            x.submod_ref(y, m),
            (x - y).rem_euclid_ref(m),
            "submod: x = {}, y = {}, m = {}",
            x,
            y,
            m
        );
        assert_eq!(
            x.negmod_ref(m),
            x.negate_ref().rem_euclid_ref(m),
            "negmod: x = {}, m = {}",
            x,
            m
        );
        assert_eq!(
            x.mulmod_ref(y, m),
            (x * y).rem_euclid_ref(m),
            "mulmod: x = {}, y = {}, m = {}",
            x,
            y,
            m
        );
    }

    #[test]
    fn every_small_triple() {
        for m in (-9i64..=9).filter(|&m| m != 0) {
            for a in -20i64..=20 {
                for b in -20i64..=20 {
                    assert_matches_i128(a, b, m);
                }
            }
        }
    }

    fn i64_power_of_two_neighbors() -> Vec<i64> {
        let mut values: Vec<i64> = Vec::new();
        values.push(0);
        for k in [1u32, 31, 32, 63] {
            let p = 1i128 << k;
            for magnitude in [p - 1, p, p + 1] {
                for signed in [magnitude, -magnitude] {
                    if let Ok(v) = i64::try_from(signed) {
                        if !values.contains(&v) {
                            values.push(v);
                        }
                    }
                }
            }
        }
        values
    }

    #[test]
    fn power_of_two_neighbors_single_word() {
        let values = i64_power_of_two_neighbors();
        assert!(values.contains(&i64::MIN) && values.contains(&i64::MAX));
        for &m in values.iter().filter(|&&m| m != 0) {
            for &a in &values {
                for &b in &values {
                    assert_matches_i128(a, b, m);
                }
            }
        }
    }

    #[test]
    fn random_single_word() {
        let (mut rng, _) = get_seedable_rng();
        let wide = get_uniform_die(i64::MIN, i64::MAX);
        let narrow = get_uniform_die(-1000i64, 1000i64);
        for _ in 0..i16::MAX {
            let die = if rng.gen_bool(0.5) { &wide } else { &narrow };
            let m = match die.sample(&mut rng) {
                0 => 1,
                m => m,
            };
            let mut a = wide.sample(&mut rng);
            let mut b = wide.sample(&mut rng);
            if rng.gen_bool(0.5) {
                a = a.rem_euclid(m);
            }
            if rng.gen_bool(0.5) {
                b = b.rem_euclid(m);
            }
            assert_matches_i128(a, b, m);
        }
    }

    fn random_signed<R: Rng>(rng: &mut R, max_bits: usize) -> Arbi {
        let x = random_arbi(rng.gen_range(0..=max_bits));
        if rng.gen_bool(0.5) {
            x.negate()
        } else {
            x
        }
    }

    fn random_modulus<R: Rng>(rng: &mut R, max_bits: usize) -> Arbi {
        loop {
            let m = random_signed(rng, max_bits);
            if !m.is_zero() {
                return m;
            }
        }
    }

    #[test]
    fn random_multi_digit() {
        let (mut rng, _) = get_seedable_rng();
        let max_bits = 6 * Digit::BITS as usize;
        for _ in 0..5000 {
            let m = random_modulus(&mut rng, max_bits);
            let mut x = random_signed(&mut rng, 2 * max_bits);
            let mut y = random_signed(&mut rng, 2 * max_bits);
            // As in random_single_word().
            if rng.gen_bool(0.5) {
                x = x.rem_euclid_ref(&m);
            }
            if rng.gen_bool(0.5) {
                y = y.rem_euclid_ref(&m);
            }
            assert_matches_exact(&x, &y, &m);
        }
    }

    #[test]
    fn moduli_next_to_powers_of_the_base() {
        for n in 1..=3usize {
            let base_pow: Arbi = Arbi::one() << (n * Digit::BITS as usize);
            for delta in [-1i32, 0, 1] {
                let magnitude: Arbi = &base_pow + &Arbi::from(delta);
                let mut operands: Vec<Arbi> = Vec::new();
                for offset in [-1i32, 0, 1, 2] {
                    operands.push(Arbi::from(offset));
                }
                for offset in [-2i32, -1, 0, 1] {
                    operands.push(&magnitude + &Arbi::from(offset));
                }
                for m in [magnitude.clone(), magnitude.negate_ref()] {
                    for x in &operands {
                        for y in &operands {
                            assert_matches_exact(x, y, &m);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn divmod_every_small_triple() {
        for m in (-12i64..=12).filter(|&m| m != 0) {
            for a in -15i64..=15 {
                for b in -15i64..=15 {
                    let solutions: Vec<i64> = (0..m.abs())
                        .filter(|x| (b * x - a).rem_euclid(m) == 0)
                        .collect();
                    let invertible =
                        (0..m.abs()).any(|x| (b * x - 1).rem_euclid(m) == 0);
                    let got = Arbi::from(a)
                        .divmod_ref(&Arbi::from(b), &Arbi::from(m));
                    if invertible {
                        assert_eq!(solutions.len(), 1);
                        assert_eq!(
                            got.unwrap(),
                            solutions[0],
                            "a = {}, b = {}, m = {}",
                            a,
                            b,
                            m
                        );
                    } else {
                        assert_eq!(
                            got, None,
                            "a = {}, b = {}, m = {}",
                            a, b, m
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn divmod_recovers_chosen_answer() {
        let (mut rng, _) = get_seedable_rng();
        let max_bits = 4 * Digit::BITS as usize;
        let (mut invertible, mut not_invertible) = (0, 0);
        for _ in 0..3000 {
            let m = random_modulus(&mut rng, max_bits);
            let b = random_signed(&mut rng, 2 * max_bits);
            let k = random_signed(&mut rng, max_bits);
            let r = random_signed(&mut rng, 2 * max_bits).rem_euclid_ref(&m);
            let a: Arbi = &r * &b + &k * &m;

            let got = a.divmod_ref(&b, &m);
            if b.gcd_ref(&m) == 1 {
                invertible += 1;
                assert_eq!(got, Some(r), "a = {}, b = {}, m = {}", a, b, m);
            } else {
                not_invertible += 1;
                assert_eq!(got, None, "a = {}, b = {}, m = {}", a, b, m);
            }
        }
        assert!(invertible > 0 && not_invertible > 0);
    }
}
