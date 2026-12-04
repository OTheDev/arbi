/*
Copyright 2024 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

//! Utility to determine if a primitive integral type is signed or unsigned.

macro_rules! impl_is_signed {
    // Signed types (true)
    (signed: $($t:ty),*) => {
        $(
            impl IsSigned for $t {
                const IS_SIGNED: bool = true;

                fn is_signed() -> bool {
                    true
                }
            }
        )*
    };

    // Unsigned types (false)
    (unsigned: $($t:ty),*) => {
        $(
            impl IsSigned for $t {
                const IS_SIGNED: bool = false;

                fn is_signed() -> bool {
                    false
                }
            }
        )*
    };
}

#[allow(dead_code)]
pub(crate) trait IsSigned {
    const IS_SIGNED: bool;

    fn is_signed() -> bool;
}

impl_is_signed!(signed: i8, i16, i32, i64, i128, isize);
impl_is_signed!(unsigned: u8, u16, u32, u64, u128, usize);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::assertions_on_constants)]
    fn test_is_signed_signed() {
        assert!(i8::is_signed());
        assert!(i16::is_signed());
        assert!(i32::is_signed());
        assert!(i64::is_signed());
        assert!(i128::is_signed());
        assert!(isize::is_signed());

        assert!(i8::IS_SIGNED);
        assert!(i16::IS_SIGNED);
        assert!(i32::IS_SIGNED);
        assert!(i64::IS_SIGNED);
        assert!(i128::IS_SIGNED);
        assert!(isize::IS_SIGNED);
    }

    #[test]
    #[allow(clippy::assertions_on_constants)]
    fn test_is_signed_unsigned() {
        assert!(!u8::is_signed());
        assert!(!u16::is_signed());
        assert!(!u32::is_signed());
        assert!(!u64::is_signed());
        assert!(!u128::is_signed());
        assert!(!usize::is_signed());

        assert!(!u8::IS_SIGNED);
        assert!(!u16::IS_SIGNED);
        assert!(!u32::IS_SIGNED);
        assert!(!u64::IS_SIGNED);
        assert!(!u128::IS_SIGNED);
        assert!(!usize::IS_SIGNED);
    }
}
