use crate::Arbi;
use core::ops::{Add, AddAssign, Sub, SubAssign};

/// `a += &b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let mut a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// a += &b;
/// assert_eq!(a, -1358023);
/// ```
impl<'a> AddAssign<&'a Arbi> for Arbi {
    #[inline]
    fn add_assign(&mut self, other: &'a Arbi) {
        self.iadd(other, false);
    }
}

/// `a += b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let mut a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// a += b;
/// assert_eq!(a, -1358023);
/// ```
impl AddAssign<Arbi> for Arbi {
    #[inline]
    fn add_assign(&mut self, mut other: Self) {
        if other.capacity() > self.capacity() {
            core::mem::swap(self, &mut other);
        }
        *self += &other;
    }
}

/// `a + b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// let c = a + b;
/// assert_eq!(c, -1358023);
/// ```
impl Add<Arbi> for Arbi {
    type Output = Self;
    #[inline]
    fn add(mut self, other: Self) -> Self {
        if let Some(result) = Arbi::add_inline(&self, &other, false) {
            return result;
        }
        self += other;
        self
    }
}

/// `a + &b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// let c = a + &b;
/// assert_eq!(c, -1358023);
/// ```
impl<'a> Add<&'a Arbi> for Arbi {
    type Output = Self;
    #[inline]
    fn add(mut self, other: &'a Arbi) -> Self {
        if let Some(result) = Arbi::add_inline(&self, other, false) {
            return result;
        }
        self += other;
        self
    }
}

/// `&a + b`
///
/// # Examples
/// ```
/// use arbi::{Arbi, Digit};
///
/// let a = Arbi::from(-123456);
/// let b = Arbi::from(1234567);
/// let b_cap = b.capacity();
/// let c = &a + b; // In this case, no memory allocation (b's memory is
///                 // used.
/// assert_eq!(c, 1111111);
/// assert_eq!(c.capacity(), b_cap);
///
/// let a = Arbi::from(-(Digit::MAX as i128));
/// let b = Arbi::from(-1234567);
/// let b_cap = b.capacity();
/// let c = &a + b; // In this case, memory allocation may or may not occur,
///                 // depending on b's capacity.
/// assert!(c.capacity() >= b_cap);
/// ```
impl Add<Arbi> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn add(self, mut other: Arbi) -> Arbi {
        if let Some(result) = Arbi::add_inline(self, &other, false) {
            return result;
        }
        other += self;
        other
    }
}

/// `&a + &b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// let c = &a + &b;
/// assert_eq!(c, -1358023);
/// ```
impl<'b> Add<&'b Arbi> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn add(self, other: &'b Arbi) -> Arbi {
        Arbi::add_ref(self, other, false)
    }
}

/// `a -= &b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let mut a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// a -= &b;
/// assert_eq!(a, -1111111);
/// ```
impl<'a> SubAssign<&'a Arbi> for Arbi {
    #[inline]
    fn sub_assign(&mut self, other: &'a Arbi) {
        self.iadd(other, true);
    }
}

/// `a -= b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let mut a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// a -= b;
/// assert_eq!(a, -1111111);
/// ```
impl SubAssign for Arbi {
    #[inline]
    fn sub_assign(&mut self, mut other: Self) {
        if self.capacity() >= other.capacity() {
            *self -= &other;
        } else {
            // -(other - self) = self - other
            core::mem::swap(self, &mut other);
            *self -= &other;
            self.negate_mut();
        }
    }
}

/// `a - b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(-1234567);
/// let a_cap = a.capacity();
/// let b = Arbi::from(-123456);
/// let c = a - b; // no memory allocation
/// assert_eq!(c, -1111111);
/// assert_eq!(c.capacity(), a_cap);
/// ```
impl Sub<Arbi> for Arbi {
    type Output = Self;
    #[inline]
    fn sub(mut self, other: Self) -> Self {
        if let Some(result) = Arbi::add_inline(&self, &other, true) {
            return result;
        }
        self -= other;
        self
    }
}

/// `a - &b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(-1234567);
/// let a_cap = a.capacity();
/// let b = Arbi::from(-123456);
/// let c = a - &b; // no memory allocation
/// assert_eq!(c, -1111111);
/// assert_eq!(c.capacity(), a_cap);
/// ```
impl<'a> Sub<&'a Arbi> for Arbi {
    type Output = Self;
    #[inline]
    fn sub(mut self, other: &'a Arbi) -> Self {
        if let Some(result) = Arbi::add_inline(&self, other, true) {
            return result;
        }
        self -= other;
        self
    }
}

/// `&a - b`
///
/// # Examples
/// ```
/// use arbi::{Arbi, Digit};
///
/// let a = Arbi::from(1234567);
/// let b = Arbi::from(123456);
/// let b_cap = b.capacity();
/// let c = &a - b; // In this case, no memory allocation (b's memory is
///                 // used.
/// assert_eq!(c, 1111111);
/// assert_eq!(c.capacity(), b_cap);
///
/// let a = Arbi::from(-(Digit::MAX as i128));
/// let b = Arbi::from(-1234567);
/// let b_cap = b.capacity();
/// let c = &a - b; // In this case, no memory allocation
/// assert_eq!(c.capacity(), b_cap);
/// ```
impl Sub<Arbi> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn sub(self, mut other: Arbi) -> Arbi {
        if let Some(result) = Arbi::add_inline(self, &other, true) {
            return result;
        }
        // a - b = -(b - a)
        other -= self;
        other.negate_mut();
        other
    }
}

/// `&a - &b`
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let a = Arbi::from(-1234567);
/// let b = Arbi::from(-123456);
/// let c = &a - &b; // memory allocation
/// assert_eq!(c, -1111111);
/// ```
impl<'b> Sub<&'b Arbi> for &Arbi {
    type Output = Arbi;
    #[inline]
    fn sub(self, other: &'b Arbi) -> Arbi {
        Arbi::add_ref(self, other, true)
    }
}
