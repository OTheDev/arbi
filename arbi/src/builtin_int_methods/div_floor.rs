use crate::division::Rounding;
use crate::Arbi;

impl Arbi {
    /// Divide `self` by `rhs`, returning both a quotient and remainder:
    /// `(q, r)`.
    ///
    /// The quotient is rounded towards negative infinity and the remainder will
    /// have the same sign as `rhs`.
    ///
    /// # Panic
    /// Panics if `rhs` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let (a, b) = (Arbi::from(8), Arbi::from(3));
    /// let (ma, mb) = (a.negate_ref(), b.negate_ref());
    ///
    /// let (q, r) = a.divrem_floor_ref(&b);
    /// assert_eq!(q, 2);
    /// assert_eq!(r, 2);
    ///
    /// let (q, r) = a.divrem_floor_ref(&mb);
    /// assert_eq!(q, -3);
    /// assert_eq!(r, -1);
    ///
    /// let (q, r) = ma.divrem_floor_ref(&b);
    /// assert_eq!(q, -3);
    /// assert_eq!(r, 1);
    ///
    /// let (q, r) = ma.divrem_floor_ref(&mb);
    /// assert_eq!(q, 2);
    /// assert_eq!(r, -2);
    ///
    /// let (q, r) = Arbi::zero().divrem_floor_ref(&a);
    /// assert_eq!(q, 0);
    /// assert_eq!(r, 0);
    ///
    /// let (q, r) = Arbi::zero().divrem_floor_ref(&ma);
    /// assert_eq!(q, 0);
    /// assert_eq!(r, 0);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let x = Arbi::from(123456789);
    /// let (q, r) = x.divrem_floor_ref(&Arbi::zero());
    /// ```
    pub fn divrem_floor_ref(&self, rhs: &Self) -> (Self, Self) {
        let (mut q, mut r) = (Arbi::zero(), Arbi::zero());
        Self::fdivide(&mut q, &mut r, self, rhs);
        (q, r)
    }

    /// Divide `self` by `rhs` inplace, storing the quotient in `self`.
    ///
    /// The quotient is rounded towards negative infinity.
    ///
    /// # Panic
    /// Panics if `rhs` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let (three, m_three) = (Arbi::from(3), Arbi::from(-3));
    ///
    /// let mut a = Arbi::from(8);
    /// a.div_floor_mut(&three);
    /// assert_eq!(a, 2);
    ///
    /// let mut a = Arbi::from(8);
    /// a.div_floor_mut(&m_three);
    /// assert_eq!(a, -3);
    ///
    /// let mut a = Arbi::from(-8);
    /// a.div_floor_mut(&three);
    /// assert_eq!(a, -3);
    ///
    /// let mut a = Arbi::from(-8);
    /// a.div_floor_mut(&m_three);
    /// assert_eq!(a, 2);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let mut x = Arbi::from(123456789);
    /// x.div_floor_mut(&Arbi::zero());
    /// ```
    pub fn div_floor_mut(&mut self, rhs: &Self) {
        Self::divide_assign(self, rhs, Rounding::Floor);
    }

    /// Divide `self` by `rhs`, storing the remainder in `self`.
    ///
    /// The remainder will have the same sign as `rhs`.
    ///
    /// # Panic
    /// Panics if `rhs` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let (three, m_three) = (Arbi::from(3), Arbi::from(-3));
    ///
    /// let mut a = Arbi::from(8);
    /// a.rem_floor_mut(&three);
    /// assert_eq!(a, 2);
    ///
    /// let mut a = Arbi::from(8);
    /// a.rem_floor_mut(&m_three);
    /// assert_eq!(a, -1);
    ///
    /// let mut a = Arbi::from(-8);
    /// a.rem_floor_mut(&three);
    /// assert_eq!(a, 1);
    ///
    /// let mut a = Arbi::from(-8);
    /// a.rem_floor_mut(&m_three);
    /// assert_eq!(a, -2);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let mut x = Arbi::from(123456789);
    /// x.rem_floor_mut(&Arbi::zero());
    /// ```
    pub fn rem_floor_mut(&mut self, rhs: &Self) {
        Self::remainder_assign(self, rhs, Rounding::Floor);
    }

    /// Divide `self` by `rhs` inplace, storing the quotient in `self` and the
    /// remainder in `rhs`.
    ///
    /// The quotient is rounded towards negative infinity and the remainder will
    /// have the same sign as `rhs`.
    ///
    /// # Panic
    /// Panics if `rhs` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (mut a, mut b) = (Arbi::from(8), Arbi::from(3));
    /// a.divrem_floor_mut(&mut b);
    /// assert_eq!(a, 2);
    /// assert_eq!(b, 2);
    ///
    /// let (mut a, mut b) = (Arbi::from(8), Arbi::from(-3));
    /// a.divrem_floor_mut(&mut b);
    /// assert_eq!(a, -3);
    /// assert_eq!(b, -1);
    ///
    /// let (mut a, mut b) = (Arbi::from(-8), Arbi::from(3));
    /// a.divrem_floor_mut(&mut b);
    /// assert_eq!(a, -3);
    /// assert_eq!(b, 1);
    ///
    /// let (mut a, mut b) = (Arbi::from(-8), Arbi::from(-3));
    /// a.divrem_floor_mut(&mut b);
    /// assert_eq!(a, 2);
    /// assert_eq!(b, -2);
    /// ```
    ///
    /// Panics if `rhs` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let mut x = Arbi::from(123456789);
    /// x.divrem_floor_mut(&mut Arbi::zero());
    /// ```
    pub fn divrem_floor_mut(&mut self, rhs: &mut Self) {
        Self::divide_remainder_assign(self, rhs, Rounding::Floor);
    }
}

#[cfg(test)]
mod tests {
    use crate::util::test::random_arbi;
    use crate::{Arbi, Assign, Digit};

    fn check(a: &Arbi, b: &Arbi) {
        let (q, r) = a.divrem_floor_ref(b);

        let mut x = a.clone();
        x.div_floor_mut(b);
        assert_eq!(x, q, "div_floor_mut: a = {}, b = {}", a, b);
        assert!(!x.is_zero() || !x.is_negative());

        let mut x = a.clone();
        x.rem_floor_mut(b);
        assert_eq!(x, r, "rem_floor_mut: a = {}, b = {}", a, b);
        assert!(!x.is_zero() || !x.is_negative());
        assert!(x.is_zero() || x.is_negative() == b.is_negative());

        let (mut x, mut y) = (a.clone(), b.clone());
        x.divrem_floor_mut(&mut y);
        assert_eq!(x, q, "divrem_floor_mut (q): a = {}, b = {}", a, b);
        assert_eq!(y, r, "divrem_floor_mut (r): a = {}, b = {}", a, b);
        assert!(!x.is_zero() || !x.is_negative());
        assert!(!y.is_zero() || !y.is_negative());
    }

    fn check_signs(a: &Arbi, b: &Arbi) {
        let (ma, mb) = (a.negate_ref(), b.negate_ref());
        check(a, b);
        check(a, &mb);
        check(&ma, b);
        check(&ma, &mb);
    }

    #[test]
    fn random() {
        let bits = Digit::BITS as usize;
        let sizes = [
            0,
            1,
            bits - 1,
            bits,
            bits + 1,
            2 * bits - 1,
            2 * bits,
            2 * bits + 1,
            3 * bits,
            3 * bits + 7,
            5 * bits,
            17 * bits + 3,
            64 * bits,
            200 * bits + 5,
        ];
        for &size_a in &sizes {
            for &size_b in &sizes {
                for _ in 0..20 {
                    let a = random_arbi(size_a);
                    let b = random_arbi(size_b);
                    if b.is_zero() {
                        continue;
                    }
                    check_signs(&a, &b);
                }
            }
        }
    }

    #[test]
    fn exact_and_nearly_exact() {
        let bits = Digit::BITS as usize;
        for &size_b in &[1, bits, 2 * bits, 3 * bits, 9 * bits + 1] {
            for &size_k in &[0, 1, bits, 4 * bits, 70 * bits] {
                for _ in 0..20 {
                    let b = random_arbi(size_b);
                    if b.is_zero() {
                        continue;
                    }
                    let a = &b * &random_arbi(size_k);
                    check_signs(&a, &b);
                    check_signs(&(&a + 1), &b);
                    check_signs(&(&a - 1), &b);
                    check_signs(&b, &b);
                }
            }
        }
    }

    #[test]
    fn normalized_divisor_and_equal_leading_digits() {
        let bits = Digit::BITS as usize;
        for &size_b in &[bits, 2 * bits, 3 * bits, 60 * bits] {
            for &size_a in &[size_b, size_b + bits, 2 * size_b, 5 * size_b] {
                for _ in 0..20 {
                    let mut b = random_arbi(size_b);
                    b |= Arbi::one() << (size_b - 1);
                    let mut a = random_arbi(size_a);
                    a |= Arbi::one() << (size_a - 1);
                    check_signs(&a, &b);
                    check_signs(&(&b + 1), &b);
                    check_signs(&(&b - 1), &b);
                }
            }
        }
    }

    #[test]
    fn recursive_division_sizes() {
        for &(size_a, size_b) in &[
            (40000, 20000),
            (60000, 9000),
            (30000, 25000),
            (100000, 3000),
        ] {
            for _ in 0..3 {
                let a = random_arbi(size_a);
                let b = random_arbi(size_b);
                if b.is_zero() {
                    continue;
                }
                check_signs(&a, &b);
            }
        }
    }

    #[test]
    fn with_spare_capacity() {
        let b: Arbi = random_arbi(300) + 1;
        let a = random_arbi(900);
        let (q, r) = a.divrem_floor_ref(&b);
        for &extra in &[0, 1, 1000] {
            let mut x = Arbi::with_capacity_bits(900 + extra);
            x.assign(&a);
            x.div_floor_mut(&b);
            assert_eq!(x, q);

            let mut x = Arbi::with_capacity_bits(900 + extra);
            x.assign(&a);
            x.rem_floor_mut(&b);
            assert_eq!(x, r);

            let mut x = Arbi::with_capacity_bits(900 + extra);
            x.assign(&a);
            let mut y = Arbi::with_capacity_bits(300 + extra);
            y.assign(&b);
            x.divrem_floor_mut(&mut y);
            assert_eq!(x, q);
            assert_eq!(y, r);
        }
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn div_floor_mut_zero_divisor() {
        let mut a: Arbi = random_arbi(500) + 1;
        a.div_floor_mut(&Arbi::zero());
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn divrem_floor_mut_zero_divisor() {
        let mut a: Arbi = random_arbi(500) + 1;
        a.divrem_floor_mut(&mut Arbi::zero());
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn rem_floor_mut_zero_divisor() {
        let mut a: Arbi = random_arbi(500) + 1;
        a.rem_floor_mut(&Arbi::zero());
    }
}
