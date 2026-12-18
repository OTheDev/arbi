use crate::Arbi;
use core::ops::{Mul, MulAssign};

/// `a *= &b`
impl<'a> MulAssign<&'a Arbi> for Arbi {
    #[inline]
    fn mul_assign(&mut self, other: &'a Arbi) {
        self.mul_assign_(other);
    }
}

/// `a *= b`
impl MulAssign<Arbi> for Arbi {
    #[inline]
    fn mul_assign(&mut self, mut other: Arbi) {
        if other.capacity() > self.capacity() {
            core::mem::swap(self, &mut other);
        }
        *self *= &other;
    }
}

/// `a * b`
impl Mul<Arbi> for Arbi {
    type Output = Self;
    #[inline]
    fn mul(self, other: Self) -> Self::Output {
        Arbi::mul_ref(&self, &other)
        // self *= other;
        // self
    }
}

/// `a * &b`
impl<'a> Mul<&'a Arbi> for Arbi {
    type Output = Self;
    #[inline]
    fn mul(self, other: &'a Arbi) -> Self {
        Arbi::mul_ref(&self, other)
    }
}

/// `&a * b`
impl Mul<Arbi> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn mul(self, other: Arbi) -> Arbi {
        Arbi::mul_ref(self, &other)
    }
}

/// `&a * &b`
impl<'b> Mul<&'b Arbi> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn mul(self, other: &'b Arbi) -> Self::Output {
        Arbi::mul_ref(self, other)
    }
}
