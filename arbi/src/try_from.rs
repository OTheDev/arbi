//! `TryFrom<Arbi>` and `TryFrom<&Arbi>` for the primitive integer types.

use crate::Arbi;
use core::fmt;

/// The error returned when an [`Arbi`] integer is converted to a primitive
/// integer type that cannot represent its value.
///
/// # Examples
/// ```
/// use arbi::{Arbi, TryFromArbiError};
///
/// let result: Result<u8, TryFromArbiError> = u8::try_from(Arbi::from(256));
/// let error = result.unwrap_err();
/// assert_eq!(error.to_string(), "number too large to fit in target type");
///
/// let error = u8::try_from(Arbi::from(-1)).unwrap_err();
/// assert_eq!(error.to_string(), "number too small to fit in target type");
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TryFromArbiError(OutOfRange);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutOfRange {
    TooLarge,
    TooSmall,
}

impl TryFromArbiError {
    #[inline]
    fn out_of_range(value: &Arbi) -> Self {
        Self(if value.is_negative() {
            OutOfRange::TooSmall
        } else {
            OutOfRange::TooLarge
        })
    }
}

/// The messages are those of the standard library's error for an
/// out-of-range conversion between primitive integer types.
impl fmt::Display for TryFromArbiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.0 {
            OutOfRange::TooLarge => "number too large to fit in target type",
            OutOfRange::TooSmall => "number too small to fit in target type",
        })
    }
}

#[cfg(feature = "std")]
impl std::error::Error for TryFromArbiError {}

macro_rules! impl_try_from_arbi {
    ($($t:ty => $checked:ident),*) => {
        $(

/// Convert an `Arbi` integer to a primitive integer, if it has a value of
/// that type.
///
/// See also the `checked_to_*()` and `wrapping_to_*()` methods, and
/// [`Arbi::fits()`].
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// let a = Arbi::from(i32::MIN);
/// assert_eq!(i32::try_from(&a), Ok(i32::MIN));
/// assert!(i16::try_from(&a).is_err());
/// assert!(u64::try_from(&a).is_err());
/// ```
impl TryFrom<&Arbi> for $t {
    type Error = TryFromArbiError;

    #[inline]
    fn try_from(value: &Arbi) -> Result<Self, Self::Error> {
        value
            .$checked()
            .ok_or_else(|| TryFromArbiError::out_of_range(value))
    }
}

/// Convert an `Arbi` integer to a primitive integer, if it has a value of
/// that type.
///
/// See also the `checked_to_*()` and `wrapping_to_*()` methods, and
/// [`Arbi::fits()`].
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// assert_eq!(u8::try_from(Arbi::from(255)), Ok(255));
/// assert!(u8::try_from(Arbi::from(256)).is_err());
/// assert!(u8::try_from(Arbi::from(-1)).is_err());
/// ```
impl TryFrom<Arbi> for $t {
    type Error = TryFromArbiError;

    #[inline]
    fn try_from(value: Arbi) -> Result<Self, Self::Error> {
        Self::try_from(&value)
    }
}

        )*
    };
}

impl_try_from_arbi!(
    i8 => checked_to_i8,
    i16 => checked_to_i16,
    i32 => checked_to_i32,
    i64 => checked_to_i64,
    i128 => checked_to_i128,
    isize => checked_to_isize,
    u8 => checked_to_u8,
    u16 => checked_to_u16,
    u32 => checked_to_u32,
    u64 => checked_to_u64,
    u128 => checked_to_u128,
    usize => checked_to_usize
);

#[cfg(test)]
mod tests {
    use crate::{Arbi, TryFromArbiError};
    use alloc::string::ToString;

    macro_rules! test_try_from {
        ($($t:ty),*) => {
            $(
                for value in [<$t>::MIN, <$t>::MAX, 0, 1, <$t>::MAX / 2] {
                    let a = Arbi::from(value);
                    assert_eq!(<$t>::try_from(&a), Ok(value));
                    assert_eq!(<$t>::try_from(a), Ok(value));
                }
                for a in [
                    Arbi::from(<$t>::MIN) - 1,
                    Arbi::from(<$t>::MAX) + 1,
                    Arbi::from(<$t>::MAX) << 1_u32,
                    Arbi::one() << 200_u32,
                    -(Arbi::one() << 200_u32),
                ] {
                    assert_eq!(<$t>::try_from(&a), a.clone().try_into());
                    assert!(<$t>::try_from(&a).is_err(), "{}", a);
                    assert!(<$t>::try_from(a).is_err());
                }
            )*
        };
    }

    #[test]
    fn try_from_arbi_for_every_primitive_integer_type() {
        test_try_from!(
            i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
        );
    }

    #[test]
    fn try_from_agrees_with_the_checked_methods() {
        for bits in 0..140_usize {
            for a in [
                Arbi::one() << bits,
                (Arbi::one() << bits) - 1,
                -(Arbi::one() << bits),
                -(Arbi::one() << bits) - 1,
            ] {
                assert_eq!(i64::try_from(&a).ok(), a.checked_to_i64());
                assert_eq!(u64::try_from(&a).ok(), a.checked_to_u64());
                assert_eq!(i128::try_from(&a).ok(), a.checked_to_i128());
                assert_eq!(u128::try_from(&a).ok(), a.checked_to_u128());
                assert_eq!(u8::try_from(&a).ok(), a.checked_to_u8());
            }
        }
    }

    #[test]
    fn error_messages() {
        let too_small: TryFromArbiError =
            u8::try_from(Arbi::from(-1)).unwrap_err();
        let too_large = u8::try_from(Arbi::from(256)).unwrap_err();
        assert_eq!(
            too_small.to_string(),
            "number too small to fit in target type"
        );
        assert_eq!(
            too_large.to_string(),
            "number too large to fit in target type"
        );
        assert_ne!(too_small, too_large);
        assert_eq!(
            too_small,
            i64::try_from(-(Arbi::one() << 80_u32)).unwrap_err()
        );
        assert_eq!(
            too_large,
            i64::try_from(Arbi::one() << 80_u32).unwrap_err()
        );
    }
}

#[cfg(feature = "std")]
#[cfg(test)]
mod std_tests {
    use crate::Arbi;
    use std::error::Error;

    #[test]
    fn test_error_trait() {
        let error = u8::try_from(Arbi::from(256)).unwrap_err();
        assert!(error.source().is_none());
        let boxed: Box<dyn Error> = Box::new(error);
        assert!(!boxed.to_string().is_empty());
    }
}
