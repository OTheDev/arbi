//! Operations that return `None` where their unchecked counterparts panic.
//!
//! An `Arbi` cannot overflow, so there are checked forms only of the
//! operations that can fail for another reason.

use crate::{Arbi, BitCount};

impl Arbi {
    /// Returns the quotient of `self` divided by `rhs`, rounded towards zero,
    /// or `None` if `rhs` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-23);
    /// assert_eq!(a.checked_div(&Arbi::from(4)), Some(Arbi::from(-5)));
    /// assert_eq!(a.checked_div(&Arbi::zero()), None);
    /// ```
    pub fn checked_div(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            None
        } else {
            Some(self / rhs)
        }
    }

    /// Returns the remainder of `self` divided by `rhs`, with the sign of
    /// `self`, or `None` if `rhs` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-23);
    /// assert_eq!(a.checked_rem(&Arbi::from(4)), Some(Arbi::from(-3)));
    /// assert_eq!(a.checked_rem(&Arbi::zero()), None);
    /// ```
    pub fn checked_rem(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            None
        } else {
            Some(self % rhs)
        }
    }

    /// Calculates the quotient of Euclidean division of `self` by `rhs`, or
    /// returns `None` if `rhs` is zero. See [`Arbi::div_euclid_ref()`].
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-23);
    /// assert_eq!(a.checked_div_euclid(&Arbi::from(4)), Some(Arbi::from(-6)));
    /// assert_eq!(a.checked_div_euclid(&Arbi::zero()), None);
    /// ```
    pub fn checked_div_euclid(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            None
        } else {
            Some(self.div_euclid_ref(rhs))
        }
    }

    /// Calculates the least nonnegative remainder of `self (mod rhs)`, or
    /// returns `None` if `rhs` is zero. See [`Arbi::rem_euclid_ref()`].
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-23);
    /// assert_eq!(a.checked_rem_euclid(&Arbi::from(4)), Some(Arbi::from(1)));
    /// assert_eq!(a.checked_rem_euclid(&Arbi::zero()), None);
    /// ```
    pub fn checked_rem_euclid(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            None
        } else {
            Some(self.rem_euclid_ref(rhs))
        }
    }

    /// Returns the base-`base` logarithm of the number, rounded down, or
    /// `None` if the number is less than or equal to zero or `base` is less
    /// than 2.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// // 7^3 = 343
    /// assert_eq!(Arbi::from(342).checked_ilog(7), Some(2));
    /// assert_eq!(Arbi::from(343).checked_ilog(7), Some(3));
    /// assert_eq!(Arbi::zero().checked_ilog(7), None);
    /// assert_eq!(Arbi::from(-343).checked_ilog(7), None);
    /// assert_eq!(Arbi::from(343).checked_ilog(1), None);
    /// ```
    pub fn checked_ilog(&self, base: u32) -> Option<BitCount> {
        if self.is_positive() && base >= 2 {
            Some(self.ilog_ref(base))
        } else {
            None
        }
    }

    /// Returns the base 2 logarithm of the number, rounded down, or `None` if
    /// the number is less than or equal to zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// assert_eq!(Arbi::from(1023).checked_ilog2(), Some(9));
    /// assert_eq!(Arbi::from(1024).checked_ilog2(), Some(10));
    /// assert_eq!(Arbi::zero().checked_ilog2(), None);
    /// assert_eq!(Arbi::from(-1024).checked_ilog2(), None);
    /// ```
    pub fn checked_ilog2(&self) -> Option<BitCount> {
        if self.is_positive() {
            Some(self.ilog2())
        } else {
            None
        }
    }

    /// Returns the base 10 logarithm of the number, rounded down, or `None` if
    /// the number is less than or equal to zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// assert_eq!(Arbi::from(999_999).checked_ilog10(), Some(5));
    /// assert_eq!(Arbi::from(1_000_000).checked_ilog10(), Some(6));
    /// assert_eq!(Arbi::zero().checked_ilog10(), None);
    /// assert_eq!(Arbi::from(-1_000_000).checked_ilog10(), None);
    /// ```
    pub fn checked_ilog10(&self) -> Option<BitCount> {
        if self.is_positive() {
            Some(self.ilog10_ref())
        } else {
            None
        }
    }

    /// Returns the square root of the number, rounded down, or `None` if the
    /// number is negative.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// // 17^2 = 289
    /// assert_eq!(Arbi::from(288).checked_isqrt(), Some(Arbi::from(16)));
    /// assert_eq!(Arbi::from(289).checked_isqrt(), Some(Arbi::from(17)));
    /// assert_eq!(Arbi::zero().checked_isqrt(), Some(Arbi::zero()));
    /// assert_eq!(Arbi::from(-1).checked_isqrt(), None);
    /// ```
    pub fn checked_isqrt(&self) -> Option<Self> {
        if self.is_negative() {
            None
        } else {
            Some(self.isqrt_ref())
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::util::test::random_arbi;
    use crate::{Arbi, Digit, Pow};
    use alloc::vec::Vec;

    fn values() -> Vec<i128> {
        let digit = Digit::MAX as i128;
        let mut values = alloc::vec![
            0,
            1,
            2,
            3,
            7,
            10,
            digit - 1,
            digit,
            digit + 1,
            (digit + 1) * 3 + 5,
            i64::MAX as i128,
            u64::MAX as i128,
            i128::MAX / 3,
            i128::MAX,
        ];
        let negated: Vec<i128> = values.iter().map(|&value| -value).collect();
        values.extend(negated);
        values.push(i128::MIN + 1);
        values
    }

    #[test]
    fn division_agrees_with_primitive_integers() {
        for &x in &values() {
            for &y in &values() {
                let (a, b) = (Arbi::from(x), Arbi::from(y));
                assert_eq!(a.checked_div(&b), x.checked_div(y).map(Arbi::from));
                assert_eq!(a.checked_rem(&b), x.checked_rem(y).map(Arbi::from));
                assert_eq!(
                    a.checked_div_euclid(&b),
                    x.checked_div_euclid(y).map(Arbi::from),
                    "{} {}",
                    x,
                    y
                );
                assert_eq!(
                    a.checked_rem_euclid(&b),
                    x.checked_rem_euclid(y).map(Arbi::from),
                    "{} {}",
                    x,
                    y
                );
            }
        }
    }

    #[test]
    fn division_of_integers_of_many_digits() {
        let zero = Arbi::zero();
        for _ in 0..100 {
            let a = random_arbi(700);
            let b = random_arbi(300);
            assert_eq!(a.checked_div(&zero), None);
            assert_eq!(a.checked_rem(&zero), None);
            assert_eq!(a.checked_div_euclid(&zero), None);
            assert_eq!(a.checked_rem_euclid(&zero), None);
            if b.is_zero() {
                continue;
            }
            assert_eq!(a.checked_div(&b), Some(&a / &b));
            assert_eq!(a.checked_rem(&b), Some(&a % &b));
            assert_eq!(a.checked_div_euclid(&b), Some(a.div_euclid_ref(&b)));
            assert_eq!(a.checked_rem_euclid(&b), Some(a.rem_euclid_ref(&b)));
            assert_eq!(b.checked_div(&b), Some(Arbi::one()));
            assert_eq!(b.checked_rem(&b), Some(Arbi::zero()));
        }
    }

    #[test]
    fn logarithms_exist_only_for_positive_integers() {
        for &x in &values() {
            let a = Arbi::from(x);
            if x <= 0 {
                assert_eq!(a.checked_ilog2(), None, "{}", x);
                assert_eq!(a.checked_ilog10(), None, "{}", x);
                for base in [0, 1, 2, 3, 10, u32::MAX] {
                    assert_eq!(a.checked_ilog(base), None, "{} {}", x, base);
                }
                continue;
            }

            let log2 = (127 - x.leading_zeros()) as u128;
            assert_eq!(a.checked_ilog2(), Some(log2), "{}", x);
            assert_eq!(a.checked_ilog(2), Some(log2), "{}", x);
            assert_eq!(a.checked_ilog10(), a.checked_ilog(10), "{}", x);

            assert_eq!(a.checked_ilog(0), None);
            assert_eq!(a.checked_ilog(1), None);
            for base in [2_u32, 3, 7, 10, 16, 1000, u32::MAX] {
                let log = a.checked_ilog(base).unwrap() as usize;
                let below = Arbi::from(base).pow(log);
                let above = Arbi::from(base).pow(log + 1);
                assert!(below <= a && a < above, "{} {}", x, base);
            }
        }

        for digits in [3_usize, 40, 500] {
            let power = Arbi::from(10).pow(digits);
            assert_eq!(power.checked_ilog10(), Some(digits as u128));
            assert_eq!(
                Arbi::checked_ilog10(&(&power - 1)),
                Some(digits as u128 - 1)
            );
            assert_eq!((-&power).checked_ilog10(), None);
            assert_eq!((-&power).checked_ilog2(), None);
            assert_eq!((-&power).checked_ilog(7), None);
        }
    }

    #[test]
    fn square_roots_exist_only_for_nonnegative_integers() {
        for &x in &values() {
            let a = Arbi::from(x);
            match a.checked_isqrt() {
                None => assert!(x < 0, "{}", x),
                Some(root) => {
                    assert!(x >= 0, "{}", x);
                    assert!(!root.is_negative());
                    assert!(&root * &root <= a, "{}", x);
                    assert!((&root + 1) * (&root + 1) > a, "{}", x);
                }
            }
        }

        for _ in 0..50 {
            let a = random_arbi(900).abs();
            let next: Arbi = &a + 1;
            let least = &a * &a;
            let next_square: Arbi = &next * &next;
            let greatest: Arbi = &next_square - 1;
            assert_eq!(least.checked_isqrt(), Some(a.clone()));
            assert_eq!(greatest.checked_isqrt(), Some(a));
            assert_eq!(next_square.checked_isqrt(), Some(next));
            assert_eq!((-next_square).checked_isqrt(), None);
        }
    }
}
