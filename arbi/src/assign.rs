use crate::Arbi;

/// Assign a value of type `T` to an integer.
///
/// One of the main benefits of assigning and reusing an `Arbi` integer is that
/// it can potentially avoid memory allocation if there's already enough
/// capacity. In contrast, `from` methods typically involve memory allocation
/// (when the resulting integer is not zero).
///
/// # Examples
/// ```
/// use arbi::{Arbi, Assign};
///
/// let mut a = Arbi::with_capacity(10);
/// let mut capacity = a.capacity();
///
/// // From integer
/// a.assign(u128::MAX);
/// assert_eq!(a, u128::MAX);
/// assert_eq!(a.capacity(), capacity); // no memory allocation occurred
///
/// // From float
/// a.assign(f64::MAX);
/// assert_eq!(a, f64::MAX);
/// assert!(a.capacity() > capacity); // memory allocation occured because we
///                                   // needed more capacity to represent the
///                                   // value
/// capacity = a.capacity();
///
/// // From string (no need for the Assign trait)
/// if let Err(e) = a.assign_str_radix("123456789", 10) {
///     panic!("Parsing error: {}", e);
/// }
/// assert_eq!(a, 123456789);
/// assert_eq!(a.capacity(), capacity); // no memory allocation occurred
///
/// // From another Arbi integer
/// let b = Arbi::from(987654321);
/// a.assign(&b);
/// assert_eq!(a.capacity(), capacity); // no memory allocation occurred
/// ```
pub trait Assign<T> {
    /// Assign a value of type `T` to an integer.
    fn assign(&mut self, value: T);
}

/// Copies the contents of the argument `Arbi` integer into this `Arbi` integer.
/// If this `Arbi` integer already has enough capacity to represent `value`,
/// then no memory allocation occurs.
impl Assign<&Arbi> for Arbi {
    fn assign(&mut self, value: &Arbi) {
        self.vec.clear();
        self.vec.reserve(value.size());
        self.vec.extend_from_slice(&value.vec);

        self.set_negative(value.is_negative());
    }
}

#[cfg(test)]
mod tests {
    use crate::{Arbi, Assign, Digit};

    #[test]
    fn assigning_a_long_value_reserves_once() {
        let value = Arbi::one() << (100 * Digit::BITS as usize - 1);
        assert_eq!(value.size(), 100);
        for receiver in [
            Arbi::zero(),
            Arbi::from(1),
            Arbi::from(Digit::MAX) + 1,
            -(Arbi::one() << (5 * Digit::BITS as usize)),
        ] {
            let mut x = receiver;
            x.assign(&value);
            assert_eq!(x, value);
            assert_eq!(x.capacity(), value.size());
        }
    }

    #[test]
    fn assigning_within_capacity_keeps_the_capacity() {
        let mut x = Arbi::one() << (100 * Digit::BITS as usize);
        let capacity = x.capacity();
        let value = -(Arbi::one() << (50 * Digit::BITS as usize));
        x.assign(&value);
        assert_eq!(x, value);
        assert_eq!(x.capacity(), capacity);
    }
}
