//! [`Zeroize`] support, enabled by the `zeroize` feature.

use crate::Arbi;
use zeroize::Zeroize;

/// Requires the `zeroize` feature.
///
/// Overwrites the integer's internal digits and sign with zeros. The resulting
/// integer has the value `0`. If the digits are using dynamically allocated
/// memory, all of the digits are overwritten, both those in use and those
/// not in use.
///
/// `Arbi` does not zeroize itself when dropped. Wrap an integer in
/// [`Zeroizing`](zeroize::Zeroizing) for that.
///
/// # Limitations
///
/// Only the memory the integer holds when `zeroize()` is called is
/// overwritten. Copies of its digits that operations involving it or another
/// value left behind earlier are not. Operations on `Arbi` integers may leave
/// such copies:
///
/// - An integer that grows may move its digits to newly allocated memory,
///   freeing the old memory without overwriting it. Reserving enough capacity
///   up front (see [`Arbi::with_capacity_bits()`]) may avoid this.
/// - Arithmetic may use temporary storage, such as scratch space for
///   very large integer multiplication and division, that is freed without
///   being overwritten.
/// - Values moved or returned by value may leave their inline digits behind on
///   the stack (for small integers).
///
/// Operations on `Arbi` integers are also, in general, not constant-time. A
/// constant-time API for modular arithmetic is in the works.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use zeroize::{Zeroize, Zeroizing};
///
/// let mut secret = Arbi::from(u128::MAX) << 100_u32;
/// secret.zeroize();
/// assert_eq!(secret, 0);
///
/// // Zeroized when dropped
/// let secret = Zeroizing::new(Arbi::from(-0x1234_5678));
/// assert_eq!(*secret, -0x1234_5678);
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "zeroize")))]
impl Zeroize for Arbi {
    fn zeroize(&mut self) {
        self.vec.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use crate::{Arbi, Digit};
    use zeroize::{Zeroize, Zeroizing};

    #[test]
    fn inline_integers_become_zero() {
        for value in [0_i128, 1, -1, Digit::MAX as i128, -(Digit::MAX as i128)]
        {
            let mut a = Arbi::from(value);
            a.zeroize();
            assert_eq!(a, 0);
            assert_eq!(a.size(), 0);
            assert!(!a.is_negative());
            assert_eq!(a, Arbi::zero());
        }
    }

    #[test]
    fn allocated_integers_become_zero_and_keep_their_memory() {
        for negative in [false, true] {
            let mut a = Arbi::from_digits(alloc::vec![Digit::MAX; 5], negative);
            let capacity = a.capacity();
            assert!(capacity >= 5);

            a.zeroize();
            assert_eq!(a, 0);
            assert_eq!(a.size(), 0);
            assert!(!a.is_negative());
            assert_eq!(a.capacity(), capacity);

            // Still usable
            a += 7;
            assert_eq!(a, 7);
        }
    }

    #[test]
    fn zeroizing_wrapper_derefs_to_the_integer() {
        let mut a = Zeroizing::new(Arbi::from(-5));
        *a *= 3;
        assert_eq!(*a, -15);
    }
}
