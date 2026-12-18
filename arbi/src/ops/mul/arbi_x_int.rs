use crate::macros::for_all_ints;
use crate::util::IntoArbiLikeArray;
use crate::Arbi;
use core::ops::{Mul, MulAssign};

/* !impl_mul_with_int */
macro_rules! impl_mul_with_int {
    ($($int:ty),*) => {
        $(

/* (1) a ⊕= i */

impl MulAssign<$int> for Arbi {
    #[inline]
    fn mul_assign(&mut self, rhs: $int) {
        let rhs = rhs.into_arbi_like_array();
        self.mul_assign_arbi_like_view((&rhs).into());
    }
}

/* (2) a ⊕ i => a' */

impl Mul<$int> for Arbi {
    type Output = Self;
    #[inline]
    fn mul(mut self, rhs: $int) -> Self {
        self *= rhs;
        self
    }
}

/* (3) i ⊕ a => a' */

impl Mul<Arbi> for $int {
    type Output = Arbi;
    #[inline]
    fn mul(self, rhs: Arbi) -> Arbi {
        rhs * self
    }
}


/* (4) &a ⊕ i => a' */

impl Mul<$int> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn mul(self, rhs: $int) -> Arbi {
        self.clone() * rhs
    }
}

/* (5) i ⊕ &a => a' */

impl Mul<&Arbi> for $int {
    type Output = Arbi;
    #[inline]
    fn mul(self, rhs: &Arbi) -> Arbi {
        rhs * self
    }
}

        )*
    }
}
/* impl_mul_with_int! */

for_all_ints!(impl_mul_with_int);

/* !impl_mul_with_int_ref */
macro_rules! impl_mul_with_int_ref {
    ($($int:ty),*) => {
        $(

/* (1) a ⊕= &i */

impl MulAssign<&$int> for Arbi {
    #[inline]
    fn mul_assign(&mut self, rhs: &$int) {
        (*self) *= (*rhs);
    }
}

/* (2) a ⊕ &i => a' */

impl Mul<&$int> for Arbi {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: &$int) -> Self {
        self * (*rhs)
    }
}

/* (3) &i ⊕ a => a' */

impl Mul<Arbi> for &$int {
    type Output = Arbi;
    #[inline]
    fn mul(self, rhs: Arbi) -> Arbi {
        (*self) * rhs
    }
}

/* (4) &a ⊕ &i => a' */

impl Mul<&$int> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn mul(self, rhs: &$int) -> Arbi {
        self * (*rhs)
    }
}

/* (5) &i ⊕ &a => a' */

impl Mul<&Arbi> for &$int {
    type Output = Arbi;
    #[inline]
    fn mul(self, rhs: &Arbi) -> Arbi {
        (*self) * rhs
    }
}

        )*
    };
}
/* impl_mul_with_int_ref! */

for_all_ints!(impl_mul_with_int_ref);

#[cfg(test)]
mod tests {
    use crate::macros::for_all_ints;
    use crate::Arbi;

    const VALUES: [i128; 8] = [
        0,
        1,
        -1,
        i32::MAX as i128,
        i64::MIN as i128,
        u64::MAX as i128 + 1,
        0x1234_5678_9abc_def0_0fed_cba9,
        -0x1234_5678_9abc_def0_0fed_cba9,
    ];

    macro_rules! test_mul_with_int {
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
                        let product = match i128::try_from(i)
                            .ok()
                            .and_then(|wide| x.checked_mul(wide))
                        {
                            Some(product) => product,
                            None => continue,
                        };
                        let a = Arbi::from(x);
                        let (ra, ri) = (&a, &i);

                        // By value
                        assert_eq!(a.clone() * i, product);
                        assert_eq!(i * a.clone(), product);
                        assert_eq!(ra * i, product);
                        assert_eq!(i * ra, product);
                        let mut b = a.clone();
                        b *= i;
                        assert_eq!(b, product);

                        // By reference
                        assert_eq!(a.clone() * ri, product);
                        assert_eq!(ri * a.clone(), product);
                        assert_eq!(ra * ri, product);
                        assert_eq!(ri * ra, product);
                        let mut b = a.clone();
                        b *= ri;
                        assert_eq!(b, product);
                    }
                }
            )*
        };
    }

    #[test]
    fn mul_with_ints_and_int_references() {
        for_all_ints!(test_mul_with_int);
    }
}
