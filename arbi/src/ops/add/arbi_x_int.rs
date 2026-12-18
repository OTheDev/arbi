use crate::macros::for_all_ints;
use crate::util::IntoArbiLikeArray;
use crate::Arbi;
use core::ops::{Add, AddAssign, Sub, SubAssign};

/* !impl_add_with_int */
macro_rules! impl_add_with_int {
    ($($int:ty),*) => {
        $(

/* (1) a ⊕= i */

impl AddAssign<$int> for Arbi {
    #[inline]
    fn add_assign(&mut self, rhs: $int) {
        let rhs = rhs.into_arbi_like_array();
        self.iadd_with_arbi_like_view((&rhs).into());
    }
}

impl SubAssign<$int> for Arbi {
    #[inline]
    fn sub_assign(&mut self, rhs: $int) {
        let rhs = rhs.into_arbi_like_array();
        self.isub_with_arbi_like_view((&rhs).into());
    }
}

/* (2) a ⊕ i => a' */

impl Add<$int> for Arbi {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: $int) -> Arbi {
        let rhs = rhs.into_arbi_like_array();
        self.add_arbi_like_view((&rhs).into())
    }
}

impl Sub<$int> for Arbi {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: $int) -> Arbi {
        let rhs = rhs.into_arbi_like_array();
        self.sub_arbi_like_view((&rhs).into())
    }
}

/* (3) i ⊕ a => a' */

impl Add<Arbi> for $int {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: Arbi) -> Arbi {
        rhs + self
    }
}

impl Sub<Arbi> for $int {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: Arbi) -> Arbi {
        -(rhs - self)
    }
}

/* (4) &a ⊕ i => a' */

impl Add<$int> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: $int) -> Arbi {
        self.clone() + rhs
    }
}

impl Sub<$int> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: $int) -> Arbi {
        self.clone() - rhs
    }
}

/* (5) i ⊕ &a => a' */

impl Add<&Arbi> for $int {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: &Arbi) -> Arbi {
        rhs + self
    }
}

impl Sub<&Arbi> for $int {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: &Arbi) -> Arbi {
        -(rhs - self)
    }
}

        )*
    };
}
/* impl_add_with_int! */

for_all_ints!(impl_add_with_int);

/* !impl_add_with_int_ref */
macro_rules! impl_add_with_int_ref {
    ($($int:ty),*) => {
        $(

/* (1) a ⊕= &i */

impl AddAssign<&$int> for Arbi {
    #[inline]
    fn add_assign(&mut self, rhs: &$int) {
        (*self) += (*rhs);
    }
}

impl SubAssign<&$int> for Arbi {
    #[inline]
    fn sub_assign(&mut self, rhs: &$int) {
        (*self) -= (*rhs);
    }
}

/* (2) a ⊕ &i => a' */

impl Add<&$int> for Arbi {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: &$int) -> Arbi {
        self + (*rhs)
    }
}

impl Sub<&$int> for Arbi {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: &$int) -> Arbi {
        self - (*rhs)
    }
}

/* (3) &i ⊕ a => a' */

impl Add<Arbi> for &$int {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: Arbi) -> Arbi {
        (*self) + rhs
    }
}

impl Sub<Arbi> for &$int {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: Arbi) -> Arbi {
        (*self) - rhs
    }
}

/* (4) &a ⊕ &i => a' */

impl Add<&$int> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: &$int) -> Arbi {
        self + (*rhs)
    }
}

impl Sub<&$int> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: &$int) -> Arbi {
        self - (*rhs)
    }
}

/* (5) &i ⊕ &a => a' */

impl Add<&Arbi> for &$int {
    type Output = Arbi;
    #[inline]
    fn add(self, rhs: &Arbi) -> Arbi {
        (*self) + rhs
    }
}

impl Sub<&Arbi> for &$int {
    type Output = Arbi;
    #[inline]
    fn sub(self, rhs: &Arbi) -> Arbi {
        (*self) - rhs
    }
}

        )*
    };
}
/* impl_add_with_int_ref! */

for_all_ints!(impl_add_with_int_ref);

#[cfg(test)]
mod tests {
    use crate::macros::for_all_ints;
    use crate::Arbi;

    const VALUES: [i128; 9] = [
        0,
        1,
        -1,
        i64::MAX as i128,
        i64::MIN as i128,
        u64::MAX as i128 + 1,
        0x1234_5678_9abc_def0_0fed_cba9_8765_4321,
        -0x1234_5678_9abc_def0_0fed_cba9_8765_4321,
        i128::MIN / 2,
    ];

    macro_rules! test_add_sub_with_int {
        ($($int:ty),*) => {
            $(
                for x in VALUES {
                    for i in [
                        <$int>::MIN,
                        0,
                        1,
                        77,
                        <$int>::MAX >> 1,
                        <$int>::MAX,
                    ] {
                        let wide = match i128::try_from(i) {
                            Ok(wide) => wide,
                            Err(_) => continue,
                        };
                        let (sum, diff, rdiff) = match (
                            x.checked_add(wide),
                            x.checked_sub(wide),
                            wide.checked_sub(x),
                        ) {
                            (Some(s), Some(d), Some(r)) => (s, d, r),
                            _ => continue,
                        };
                        let a = Arbi::from(x);
                        let (ra, ri) = (&a, &i);

                        // By value
                        assert_eq!(a.clone() + i, sum);
                        assert_eq!(a.clone() - i, diff);
                        assert_eq!(i + a.clone(), sum);
                        assert_eq!(i - a.clone(), rdiff);
                        assert_eq!(ra + i, sum);
                        assert_eq!(ra - i, diff);
                        assert_eq!(i + ra, sum);
                        assert_eq!(i - ra, rdiff);
                        let mut b = a.clone();
                        b += i;
                        assert_eq!(b, sum);
                        let mut b = a.clone();
                        b -= i;
                        assert_eq!(b, diff);

                        // By reference
                        assert_eq!(a.clone() + ri, sum);
                        assert_eq!(a.clone() - ri, diff);
                        assert_eq!(ri + a.clone(), sum);
                        assert_eq!(ri - a.clone(), rdiff);
                        assert_eq!(ra + ri, sum);
                        assert_eq!(ra - ri, diff);
                        assert_eq!(ri + ra, sum);
                        assert_eq!(ri - ra, rdiff);
                        let mut b = a.clone();
                        b += ri;
                        assert_eq!(b, sum);
                        let mut b = a.clone();
                        b -= ri;
                        assert_eq!(b, diff);
                    }
                }
            )*
        };
    }

    #[test]
    fn add_sub_with_ints_and_int_references() {
        for_all_ints!(test_add_sub_with_int);
    }
}
