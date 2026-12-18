use crate::Arbi;

impl Arbi {
    /// Computes the absolute difference between `self` and `other`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// assert_eq!(Arbi::from(8000).abs_diff(Arbi::from(10000)), 2000);
    /// assert_eq!(Arbi::from(-10000).abs_diff(Arbi::from(8000)), 18000);
    /// assert_eq!(Arbi::from(-10000).abs_diff(Arbi::from(-11000)), 1000);
    /// ```
    ///
    /// # Complexity
    /// \\( O(n) \\)
    pub fn abs_diff(self, other: Self) -> Self {
        let mut ret = if self.size() > other.size() {
            self - other
        } else {
            other - self
        };
        ret.abs_mut();
        ret
    }

    /// Computes the absolute difference between `self` and `other`.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Assign};
    ///
    /// let mut a = Arbi::from(8000);
    ///
    /// let b = Arbi::from(10000);
    /// a.abs_diff_mut(&b);
    /// assert_eq!(a, 2000);
    ///
    /// a.assign(-10000);
    /// let b = Arbi::from(8000);
    /// a.abs_diff_mut(&b);
    /// assert_eq!(a, 18000);
    ///
    /// a.assign(-10000);
    /// let b = Arbi::from(-11000);
    /// a.abs_diff_mut(&b);
    /// assert_eq!(a, 1000);
    /// ```
    ///
    /// # Complexity
    /// \\( O(n) \\)
    pub fn abs_diff_mut(&mut self, other: &Self) {
        *self -= other;
        self.abs_mut();
    }

    /// Computes the absolute difference between `self` and `other`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    /// assert_eq!(Arbi::from(8000).abs_diff_ref(&Arbi::from(10000)), 2000);
    /// assert_eq!(Arbi::from(-10000).abs_diff_ref(&Arbi::from(8000)), 18000);
    /// assert_eq!(Arbi::from(-10000).abs_diff_ref(&Arbi::from(-11000)), 1000);
    /// ```
    ///
    /// # Complexity
    /// \\( O(n) \\)
    pub fn abs_diff_ref(&self, other: &Self) -> Self {
        let clone: Arbi;
        let mut ret: Arbi;
        if self.size() > other.size() {
            clone = self.clone();
            ret = clone - other;
        } else {
            clone = other.clone();
            ret = clone - self;
        }
        ret.abs_mut();
        ret
    }
}

#[cfg(test)]
mod tests {
    use crate::{Arbi, DDigit, Digit};

    #[test]
    fn operands_of_different_sizes() {
        let two_digits = (Digit::MAX as DDigit + 1) as i128;
        let values = [
            0,
            3,
            -3,
            two_digits,
            -two_digits,
            two_digits + 5,
            i128::MIN / 2,
        ];
        for a in values {
            for b in values {
                let expected = a.abs_diff(b);
                let (x, y) = (Arbi::from(a), Arbi::from(b));
                assert_eq!(x.abs_diff_ref(&y), expected);
                assert_eq!(x.clone().abs_diff(y.clone()), expected);
                let mut z = x;
                z.abs_diff_mut(&y);
                assert_eq!(z, expected);
            }
        }
    }
}
