use crate::division::Rounding;
use crate::Arbi;

impl Arbi {
    /// Calculates the quotient of Euclidean division of `self` by `rhs`.
    ///
    /// # See also
    /// - [`div_euclid()`](https://doc.rust-lang.org/std/primitive.i64.html#method.div_euclid)
    ///   for built-in integer types.
    /// - [`Arbi::divrem_euclid_ref()`].
    ///
    /// # Panics
    /// This function will panic if `rhs` is `0`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let mut a = Arbi::from(9);
    /// let mut b = Arbi::from(5);
    ///
    /// assert_eq!(a.div_euclid_ref(&b), 1);
    ///
    /// b.negate_mut();
    /// assert_eq!(a.div_euclid_ref(&b), -1);
    ///
    /// a.negate_mut();
    /// b.negate_mut();
    /// assert_eq!(a.div_euclid_ref(&b), -2);
    ///
    /// b.negate_mut();
    /// assert_eq!(a.div_euclid_ref(&b), 2);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let num = Arbi::from(9);
    /// let den = Arbi::zero();
    /// num.div_euclid_ref(&den);
    /// ```
    ///
    /// # Complexity
    /// \\( O(m \cdot n) \\)
    pub fn div_euclid_ref(&self, rhs: &Self) -> Arbi {
        let (quot, _) = self.divrem_euclid_ref(rhs);
        quot
    }

    /// Calculates the least nonnegative remainder of `self (mod rhs)`.
    ///
    /// # See also
    /// - [`rem_euclid()`](https://doc.rust-lang.org/std/primitive.i64.html#method.rem_euclid)
    ///   for built-in integer types.
    /// - [`Arbi::divrem_euclid_ref()`].
    ///
    /// # Panics
    /// This function will panic if `rhs` is `0`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let mut a = Arbi::from(9);
    /// let mut b = Arbi::from(5);
    ///
    /// assert_eq!(a.rem_euclid_ref(&b), 4);
    ///
    /// b.negate_mut();
    /// assert_eq!(a.rem_euclid_ref(&b), 4);
    ///
    /// a.negate_mut();
    /// b.negate_mut();
    /// assert_eq!(a.rem_euclid_ref(&b), 1);
    ///
    /// b.negate_mut();
    /// assert_eq!(a.rem_euclid_ref(&b), 1);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let num = Arbi::from(9);
    /// let den = Arbi::zero();
    /// num.rem_euclid_ref(&den);
    /// ```
    ///
    /// # Complexity
    /// \\( O(m \cdot n) \\)
    pub fn rem_euclid_ref(&self, rhs: &Self) -> Arbi {
        let (_, rem) = self.divrem_euclid_ref(rhs);
        rem
    }

    // TODO: see if we need to increase the reserve amount to minimize
    // allocations. Also, see if we can do all of this in the same pass as the
    // main algo.

    /// Same as `(self.div_euclid_ref(rhs), self.rem_euclid_ref(rhs))`, but in
    /// one pass.
    ///
    /// # Panics
    /// This function will panic if `rhs` is `0`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let mut a = Arbi::from(9);
    /// let mut b = Arbi::from(5);
    ///
    /// let (quo, rem) = a.divrem_euclid_ref(&b);
    /// assert!(quo == 1 && rem == 4);
    ///
    /// b.negate_mut();
    /// let (quo, rem) = a.divrem_euclid_ref(&b);
    /// assert!(quo == -1 && rem == 4);
    ///
    /// a.negate_mut();
    /// b.negate_mut();
    /// let (quo, rem) = a.divrem_euclid_ref(&b);
    /// assert!(quo == -2 && rem == 1);
    ///
    /// b.negate_mut();
    /// let (quo, rem) = a.divrem_euclid_ref(&b);
    /// assert!(quo == 2 && rem == 1);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let num = Arbi::from(9);
    /// let den = Arbi::zero();
    /// num.divrem_euclid_ref(&den);
    /// ```
    ///
    /// # Complexity
    /// \\( O(m \cdot n) \\)
    pub fn divrem_euclid_ref(&self, rhs: &Self) -> (Arbi, Arbi) {
        let (mut quot, mut rem) = self.divrem(rhs);
        if rem.is_negative() {
            if rhs.is_negative() {
                // rhs < 0
                rem -= rhs;
                quot += 1;
            } else {
                // rhs > 0
                rem += rhs;
                quot -= 1;
            }
        }
        (quot, rem)
    }

    /// Calculates the quotient of Euclidean division of `self` by `rhs`,
    /// storing the result inplace in `self`.
    ///
    /// See [`Arbi::div_euclid_ref()`].
    ///
    /// # Panics
    /// This function will panic if `rhs` is `0`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let (four, m_four) = (Arbi::from(4), Arbi::from(-4));
    ///
    /// let mut a = Arbi::from(-7);
    /// a.div_euclid_mut(&four);
    /// assert_eq!(a, -2);
    ///
    /// let mut a = Arbi::from(-7);
    /// a.div_euclid_mut(&m_four);
    /// assert_eq!(a, 2);
    /// ```
    pub fn div_euclid_mut(&mut self, rhs: &Self) {
        Self::divide_assign(self, rhs, Rounding::Euclid);
    }

    /// Calculates the least nonnegative remainder of `self (mod rhs)`, storing
    /// the result in `self` inplace.
    ///
    /// See [`Arbi::rem_euclid_ref()`].
    ///
    /// # Panics
    /// This function will panic if `rhs` is `0`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let (four, m_four) = (Arbi::from(4), Arbi::from(-4));
    ///
    /// let mut a = Arbi::from(-7);
    /// a.rem_euclid_mut(&four);
    /// assert_eq!(a, 1);
    ///
    /// let mut a = Arbi::from(-7);
    /// a.rem_euclid_mut(&m_four);
    /// assert_eq!(a, 1);
    /// ```
    pub fn rem_euclid_mut(&mut self, rhs: &Self) {
        Self::remainder_assign(self, rhs, Rounding::Euclid);
    }

    /// Divide `self` by `rhs` inplace, storing the quotient of Euclidean
    /// division in `self` and the least nonnegative remainder of
    /// `self (mod rhs)` in `rhs`.
    ///
    /// See [`Arbi::divrem_euclid_ref()`].
    ///
    /// # Panics
    /// This function will panic if `rhs` is `0`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (mut a, mut b) = (Arbi::from(-7), Arbi::from(4));
    /// a.divrem_euclid_mut(&mut b);
    /// assert_eq!(a, -2);
    /// assert_eq!(b, 1);
    ///
    /// let (mut a, mut b) = (Arbi::from(-7), Arbi::from(-4));
    /// a.divrem_euclid_mut(&mut b);
    /// assert_eq!(a, 2);
    /// assert_eq!(b, 1);
    /// ```
    pub fn divrem_euclid_mut(&mut self, rhs: &mut Self) {
        Self::divide_remainder_assign(self, rhs, Rounding::Euclid);
    }
}

#[cfg(test)]
mod tests {
    use crate::util::qdigit::get_uniform_sqdigit_die;
    use crate::util::test::get_seedable_rng;
    use crate::{Arbi, SDDigit, SDigit, SQDigit};

    #[test]
    fn in_place() {
        for (a, b) in crate::util::test::division_operands() {
            let (q, r) = a.divrem_euclid_ref(&b);

            let mut x = a.clone();
            x.div_euclid_mut(&b);
            assert_eq!(x, q, "a = {}, b = {}", a, b);
            assert!(!x.is_zero() || !x.is_negative());

            let mut x = a.clone();
            x.rem_euclid_mut(&b);
            assert_eq!(x, r, "a = {}, b = {}", a, b);
            assert!(!x.is_negative());

            let (mut x, mut y) = (a.clone(), b.clone());
            x.divrem_euclid_mut(&mut y);
            assert_eq!(x, q, "a = {}, b = {}", a, b);
            assert_eq!(y, r, "a = {}, b = {}", a, b);
            assert!(!x.is_zero() || !x.is_negative());
            assert!(!y.is_negative());
        }
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn div_euclid_mut_zero_divisor() {
        Arbi::from(7).div_euclid_mut(&Arbi::zero());
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn rem_euclid_mut_zero_divisor() {
        Arbi::from(7).rem_euclid_mut(&Arbi::zero());
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn divrem_euclid_mut_zero_divisor() {
        Arbi::from(7).divrem_euclid_mut(&mut Arbi::zero());
    }

    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();

        let udist_sd = get_uniform_sqdigit_die(
            SQDigit::try_from(SDigit::MIN).unwrap(),
            SQDigit::try_from(SDigit::MAX).unwrap(),
        );
        let udist_sdd = get_uniform_sqdigit_die(
            SQDigit::try_from(SDDigit::MIN).unwrap(),
            SQDigit::try_from(SDDigit::MAX).unwrap(),
        );
        let udist_sqd = get_uniform_sqdigit_die(SQDigit::MIN, SQDigit::MAX);

        for _ in 0..i16::MAX {
            for (udist, mn) in &[
                (&udist_sd, SQDigit::try_from(SDigit::MIN).unwrap()),
                (&udist_sdd, SQDigit::try_from(SDDigit::MIN).unwrap()),
                (&udist_sqd, SQDigit::MIN),
            ] {
                let (a_in, b_in) =
                    (udist.sample(&mut rng), udist.sample(&mut rng));
                let (a, b) = (Arbi::from(a_in), Arbi::from(b_in));

                if b == 0 {
                    continue;
                }
                if a == *mn && b == -1 {
                    continue;
                }

                let (quot, rem) = a.divrem_euclid_ref(&b);

                assert_eq!(
                    quot,
                    a_in.div_euclid(b_in),
                    "Quot mismatch for a_in: {}, b_in: {}",
                    a_in,
                    b_in
                );
                assert_eq!(
                    rem,
                    a_in.rem_euclid(b_in),
                    "Rem mismatch for a_in: {}, b_in: {}",
                    a_in,
                    b_in
                );
            }
        }
    }
}
