use crate::digits::Digits;
use crate::Arbi;

impl Arbi {
    /// A constant `Arbi` integer representing `0`.
    pub const ZERO: Arbi = Arbi::new();

    /// A constant `Arbi` integer representing `1`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// const ONE: Arbi = Arbi::ONE;
    /// assert_eq!(ONE, 1);
    /// ```
    pub const ONE: Arbi = Arbi {
        vec: Digits::from_nonzero_digit(1, false),
    };

    /// A constant `Arbi` integer representing `-1`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// const NEG_ONE: Arbi = Arbi::NEG_ONE;
    /// assert_eq!(NEG_ONE, -1);
    /// ```
    pub const NEG_ONE: Arbi = Arbi {
        vec: Digits::from_nonzero_digit(1, true),
    };

    /// Return an `Arbi` integer with value `0`.
    ///
    /// Equivalent to [`Arbi::new()`].
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let zero = Arbi::zero();
    /// assert_eq!(zero, 0);
    /// ```
    ///
    /// # Complexity
    /// \\( O(1) \\)
    #[inline(always)]
    pub const fn zero() -> Self {
        Arbi::new()
    }

    /// Return an `Arbi` integer with value `1`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let one = Arbi::one();
    /// assert_eq!(one, 1);
    /// ```
    ///
    /// # Complexity
    /// \\( O(1) \\)
    #[inline(always)]
    pub const fn one() -> Self {
        Arbi::ONE
    }

    /// Return an `Arbi` integer with value `-1`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// let neg_one = Arbi::neg_one();
    /// assert_eq!(neg_one, -1);
    /// ```
    ///
    /// # Complexity
    /// \\( O(1) \\)
    #[inline(always)]
    pub const fn neg_one() -> Self {
        Arbi::NEG_ONE
    }
}

#[cfg(test)]
mod tests {
    use crate::Arbi;

    // Usable where a constant is required
    const ZERO: Arbi = Arbi::zero();
    const ONE: Arbi = Arbi::one();
    const NEG_ONE: Arbi = Arbi::neg_one();

    #[test]
    fn constants_have_their_values_without_allocated_memory() {
        for (constant, value) in [
            (Arbi::ZERO, 0_i32),
            (ZERO, 0),
            (Arbi::ONE, 1),
            (ONE, 1),
            (Arbi::one(), 1),
            (Arbi::NEG_ONE, -1),
            (NEG_ONE, -1),
            (Arbi::neg_one(), -1),
        ] {
            assert_eq!(constant, value);
            assert_eq!(constant, Arbi::from(value));
            assert_eq!(constant.is_negative(), value < 0);
            assert_eq!(constant.size(), usize::from(value != 0));
            assert!(constant.vec.as_inline().is_some());
        }
    }

    #[test]
    fn constants_take_part_in_arithmetic() {
        let mut x = Arbi::ONE;
        x += Arbi::ONE;
        assert_eq!(x, 2);
        x *= Arbi::NEG_ONE;
        assert_eq!(x, -2);
        x -= Arbi::NEG_ONE;
        assert_eq!(x, -1);
        assert_eq!(x, Arbi::NEG_ONE);
        assert_eq!(-Arbi::ONE, Arbi::NEG_ONE);
        assert_eq!(Arbi::ONE + Arbi::NEG_ONE, Arbi::ZERO);
        // A constant is not changed by using it.
        assert_eq!(Arbi::ONE, 1);
    }
}
