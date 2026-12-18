use crate::to_twos_complement::{ByteOrder, TwosComplement};
use crate::{Arbi, Digit};

const DIGIT_BYTES: usize = core::mem::size_of::<Digit>();

impl Arbi {
    fn into_negative_from_twos_complement(mut self, n_bytes: usize) -> Self {
        let remainder = n_bytes % DIGIT_BYTES;
        debug_assert_eq!(
            self.vec.len(),
            n_bytes / DIGIT_BYTES + usize::from(remainder > 0)
        );
        if remainder > 0 {
            if let Some(last) = self.vec.last_mut() {
                *last |= Digit::MAX << (8 * remainder);
            }
        }
        self.vec.to_twos_complement(ByteOrder::Le);
        self.set_negative(true);
        self.trim();
        self
    }

    /// Creates an `Arbi` integer from its representation as a byte array
    /// in little endian, interpreted as a nonnegative integer.
    ///
    /// If `bytes` is empty, [`Arbi::zero()`] is returned.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let bytes = [0x78, 0x56, 0x34, 0x12, 0x34, 0x56, 0x78, 0x90];
    ///
    /// let value = Arbi::from_le_bytes_magnitude(&bytes);
    /// assert_eq!(value, 0x9078563412345678_u64);
    /// assert_eq!(value, u64::from_le_bytes(bytes));
    ///
    /// let zero = Arbi::from_le_bytes_magnitude(&[]);
    /// assert_eq!(zero, 0);
    /// ```
    pub fn from_le_bytes_magnitude(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Arbi::zero();
        }
        let full_chunks = bytes.len() / DIGIT_BYTES;
        let remainder = bytes.len() % DIGIT_BYTES;
        let mut num =
            Arbi::with_capacity(full_chunks + usize::from(remainder > 0));
        let digits = bytes
            .chunks_exact(DIGIT_BYTES)
            .map(|chunk| Digit::from_le_bytes(chunk.try_into().unwrap()));
        match num.vec.as_mut_vec() {
            Some(vec) => vec.extend(digits),
            None => {
                for digit in digits {
                    num.vec.push(digit);
                }
            }
        }
        if remainder > 0 {
            let mut last_bytes = [0u8; DIGIT_BYTES];
            last_bytes[..remainder]
                .copy_from_slice(&bytes[full_chunks * DIGIT_BYTES..]);
            let last_digit = Digit::from_le_bytes(last_bytes);
            num.vec.push(last_digit);
        }
        num.trim();
        num
    }

    /// Creates an `Arbi` integer from its representation as a byte array
    /// in big endian, interpreted as a nonnegative integer.
    ///
    /// If `bytes` is empty, [`Arbi::zero()`] is returned.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let bytes = [0x12, 0x34, 0x56, 0x78, 0x12, 0x34, 0x56, 0x78];
    ///
    /// let value = Arbi::from_be_bytes_magnitude(&bytes);
    /// assert_eq!(value, 0x1234567812345678_u64);
    /// assert_eq!(value, u64::from_be_bytes(bytes));
    ///
    /// let zero = Arbi::from_be_bytes_magnitude(&[]);
    /// assert_eq!(zero, 0);
    ///
    /// let bytes = [0x01, 0x12, 0x34, 0x56, 0x78, 0x12, 0x34, 0x56, 0x78];
    /// let value = Arbi::from_be_bytes_magnitude(&bytes);
    /// assert_eq!(value, 0x011234567812345678_u128);
    /// ```
    pub fn from_be_bytes_magnitude(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Arbi::zero();
        }
        let full_chunks = bytes.len() / DIGIT_BYTES;
        let remainder = bytes.len() % DIGIT_BYTES;
        let mut num =
            Arbi::with_capacity(full_chunks + usize::from(remainder > 0));
        let digits = bytes
            .rchunks_exact(DIGIT_BYTES)
            .map(|chunk| Digit::from_be_bytes(chunk.try_into().unwrap()));
        match num.vec.as_mut_vec() {
            Some(vec) => vec.extend(digits),
            None => {
                for digit in digits {
                    num.vec.push(digit);
                }
            }
        }
        if remainder > 0 {
            let mut last_bytes = [0u8; DIGIT_BYTES];
            last_bytes[DIGIT_BYTES - remainder..]
                .copy_from_slice(&bytes[0..remainder]);
            let last_digit = Digit::from_be_bytes(last_bytes);
            num.vec.push(last_digit);
        }
        num.trim();
        num
    }

    /// Creates an `Arbi` integer from its representation as a byte array
    /// in little endian, interpreted as a signed integer.
    ///
    /// If `bytes` is empty, [`Arbi::zero()`] is returned.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// // Positive
    /// let bytes = [0x78, 0x56, 0x34, 0x12, 0x78, 0x56, 0x34, 0x12];
    /// let value = Arbi::from_le_bytes(&bytes);
    /// assert_eq!(value, 0x1234567812345678_i64);
    /// assert_eq!(value, i64::from_le_bytes(bytes));
    ///
    /// // Negative
    /// let bytes = [0xb3, 0xb3, 0xb4, 0xb5, 0xb2, 0xb3, 0xb4, 0xb5];
    /// let value = Arbi::from_le_bytes(&bytes);
    /// assert_eq!(value, i64::from_le_bytes(bytes));
    ///
    /// // Zero
    /// let bytes = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00];
    /// let value = Arbi::from_le_bytes(&bytes);
    /// assert_eq!(value, 0);
    /// assert_eq!(value, i64::from_le_bytes(bytes));
    ///
    /// let zero = Arbi::from_le_bytes(&[]);
    /// assert_eq!(zero, 0);
    ///
    /// let bytes = [0xfe, 0xff, 0xff];
    /// let value = Arbi::from_le_bytes(&bytes);
    /// assert_eq!(value, -2);
    /// ```
    pub fn from_le_bytes(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Arbi::zero();
        }
        let is_negative = bytes.last().map_or(false, |&b| b & 0x80 != 0);
        // TODO: one pass?
        let num = Self::from_le_bytes_magnitude(bytes);
        if is_negative {
            num.into_negative_from_twos_complement(bytes.len())
        } else {
            num
        }
    }

    /// Creates an `Arbi` integer from its representation as a byte array
    /// in big endian, interpreted as a signed integer.
    ///
    /// If `bytes` is empty, [`Arbi::zero()`] is returned.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// // Positive
    /// let bytes = [0x12, 0x34, 0x56, 0x78, 0x12, 0x34, 0x56, 0x78];
    /// let value = Arbi::from_be_bytes(&bytes);
    /// assert_eq!(value, 0x1234567812345678_i64);
    /// assert_eq!(value, i64::from_be_bytes(bytes));
    ///
    /// // Negative
    /// let bytes = [0xb5, 0xb4, 0xb3, 0xb2, 0xb5, 0xb4, 0xb3, 0xb3];
    /// let value = Arbi::from_be_bytes(&bytes);
    /// assert_eq!(value, i64::from_be_bytes(bytes));
    ///
    /// // Zero
    /// let bytes = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00];
    /// let value = Arbi::from_be_bytes(&bytes);
    /// assert_eq!(value, 0);
    /// assert_eq!(value, i64::from_be_bytes(bytes));
    ///
    /// let zero = Arbi::from_be_bytes(&[]);
    /// assert_eq!(zero, 0);
    ///
    /// let bytes = [0xff, 0xff, 0xfe];
    /// let value = Arbi::from_be_bytes(&bytes);
    /// assert_eq!(value, -2);
    /// ```
    pub fn from_be_bytes(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Arbi::zero();
        }
        let is_negative = bytes[0] & 0x80 != 0;
        // TODO: one pass?
        let num = Self::from_be_bytes_magnitude(bytes);
        if is_negative {
            num.into_negative_from_twos_complement(bytes.len())
        } else {
            num
        }
    }

    /// Creates an integer value from its memory representation as a byte array
    /// in native endianness, interpreted as a nonnegative integer.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let bytes = if cfg!(target_endian = "big") {
    ///     [0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34, 0x56]
    /// } else {
    ///     [0x56, 0x34, 0x12, 0x90, 0x78, 0x56, 0x34, 0x12]
    /// };
    ///
    /// let a = Arbi::from_ne_bytes_magnitude(&bytes);
    /// assert_eq!(a, 0x1234567890123456_i64);
    /// assert_eq!(a, i64::from_ne_bytes(bytes));
    /// ```
    pub fn from_ne_bytes_magnitude(bytes: &[u8]) -> Self {
        if cfg!(target_endian = "big") {
            Self::from_be_bytes_magnitude(bytes)
        } else {
            Self::from_le_bytes_magnitude(bytes)
        }
    }

    /// Creates an integer value from its memory representation as a byte array
    /// in native endianness, interpreted as a signed integer.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let bytes = if cfg!(target_endian = "big") {
    ///     [0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34, 0x56]
    /// } else {
    ///     [0x56, 0x34, 0x12, 0x90, 0x78, 0x56, 0x34, 0x12]
    /// };
    ///
    /// let a = Arbi::from_ne_bytes(&bytes);
    /// assert_eq!(a, 0x1234567890123456_i64);
    /// assert_eq!(a, i64::from_ne_bytes(bytes));
    /// ```
    pub fn from_ne_bytes(bytes: &[u8]) -> Self {
        if cfg!(target_endian = "big") {
            Self::from_be_bytes(bytes)
        } else {
            Self::from_le_bytes(bytes)
        }
    }

    /// Deprecated name for [`Arbi::from_le_bytes()`].
    #[deprecated(
        since = "0.10.0",
        note = "use `from_le_bytes()`, which now has these semantics"
    )]
    pub fn from_le_bytes_signed(bytes: &[u8]) -> Self {
        Self::from_le_bytes(bytes)
    }

    /// Deprecated name for [`Arbi::from_be_bytes()`].
    #[deprecated(
        since = "0.10.0",
        note = "use `from_be_bytes()`, which now has these semantics"
    )]
    pub fn from_be_bytes_signed(bytes: &[u8]) -> Self {
        Self::from_be_bytes(bytes)
    }

    /// Deprecated name for [`Arbi::from_ne_bytes()`].
    #[deprecated(
        since = "0.10.0",
        note = "use `from_ne_bytes()`, which now has these semantics"
    )]
    pub fn from_ne_bytes_signed(bytes: &[u8]) -> Self {
        Self::from_ne_bytes(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    extern crate std;
    use crate::util::test::{get_seedable_rng, Rng};
    use alloc::vec;
    use alloc::vec::Vec;

    fn reference(le_bytes: &[u8]) -> Arbi {
        let mut value = reference_unsigned(le_bytes);
        if le_bytes.last().map_or(false, |&b| b & 0x80 != 0) {
            value -= Arbi::one() << (8 * le_bytes.len());
        }
        value
    }

    fn check(le_bytes: &[u8]) {
        let expected = reference(le_bytes);
        assert_eq!(
            Arbi::from_le_bytes(le_bytes),
            expected,
            "le_bytes: {:?}",
            le_bytes
        );
        let be_bytes: Vec<u8> = le_bytes.iter().rev().copied().collect();
        assert_eq!(
            Arbi::from_be_bytes(&be_bytes),
            expected,
            "be_bytes: {:?}",
            be_bytes
        );
    }

    fn reference_unsigned(le_bytes: &[u8]) -> Arbi {
        let mut value = Arbi::zero();
        for &byte in le_bytes.iter().rev() {
            value <<= 8_u32;
            value += byte;
        }
        value
    }

    #[test]
    fn unsigned_any_length() {
        let (mut rng, _) = get_seedable_rng();
        for len in 0..=(5 * DIGIT_BYTES + 1) {
            let mut bytes = vec![0u8; len];
            for i in 0..500 {
                rng.fill(&mut bytes[..]);
                if i % 5 == 0 && len > 0 {
                    bytes[len - 1] = 0;
                }
                let expected = reference_unsigned(&bytes);
                assert_eq!(Arbi::from_le_bytes_magnitude(&bytes), expected);
                bytes.reverse();
                assert_eq!(Arbi::from_be_bytes_magnitude(&bytes), expected);
            }
        }
    }

    #[test]
    fn signed_any_length() {
        let (mut rng, _) = get_seedable_rng();
        for len in 1..=(5 * DIGIT_BYTES + 1) {
            let mut bytes = vec![0u8; len];
            for _ in 0..500 {
                rng.fill(&mut bytes[..]);
                check(&bytes);
            }
            for (low, high) in [
                (0x00, 0x80),
                (0xff, 0x7f),
                (0xff, 0xff),
                (0x00, 0xff),
                (0x00, 0x00),
                (0x01, 0x80),
            ] {
                bytes.fill(low);
                bytes[len - 1] = high;
                check(&bytes);
            }
        }
    }

    #[test]
    fn signed_small_primitives() {
        for x in i8::MIN..=i8::MAX {
            assert_eq!(Arbi::from_le_bytes(&x.to_le_bytes()), x);
            assert_eq!(Arbi::from_be_bytes(&x.to_be_bytes()), x);
            assert_eq!(Arbi::from_ne_bytes(&x.to_ne_bytes()), x);
        }
        for x in i16::MIN..=i16::MAX {
            assert_eq!(Arbi::from_le_bytes(&x.to_le_bytes()), x);
            assert_eq!(Arbi::from_be_bytes(&x.to_be_bytes()), x);
            assert_eq!(Arbi::from_ne_bytes(&x.to_ne_bytes()), x);
        }
        for x in [i32::MIN, i32::MIN + 1, -65537, -1, 0, 1, i32::MAX] {
            assert_eq!(Arbi::from_le_bytes(&x.to_le_bytes()), x);
            assert_eq!(Arbi::from_be_bytes(&x.to_be_bytes()), x);
            assert_eq!(Arbi::from_ne_bytes(&x.to_ne_bytes()), x);
        }
    }

    #[test]
    fn test_random_from_le_bytes_signed() {
        let (mut rng, _) = get_seedable_rng();

        // i64
        for _ in 0..i16::MAX {
            let mut bytes = [0u8; 8];
            rng.fill(&mut bytes);

            let expected_value = i64::from_le_bytes(bytes);
            let arbi_value = Arbi::from_le_bytes(&bytes);
            assert_eq!(
                arbi_value, expected_value,
                "Test failed for bytes: {:?}, arbi: {}",
                bytes, arbi_value
            );

            let expected_value = i64::from_be_bytes(bytes);
            let arbi_value = Arbi::from_be_bytes(&bytes);
            assert_eq!(
                arbi_value, expected_value,
                "Test failed for bytes: {:?}, arbi: {}",
                bytes, arbi_value
            );

            let expected_value = i64::from_ne_bytes(bytes);
            let arbi_value = Arbi::from_ne_bytes(&bytes);
            assert_eq!(
                arbi_value, expected_value,
                "Test failed for bytes: {:?}, arbi: {}",
                bytes, arbi_value
            );
        }

        // i128
        for _ in 0..i16::MAX {
            let mut bytes = [0u8; 16];
            rng.fill(&mut bytes);

            let expected_value = i128::from_le_bytes(bytes);
            let arbi_value = Arbi::from_le_bytes(&bytes);
            assert_eq!(
                arbi_value, expected_value,
                "Test failed for bytes: {:?}, arbi: {}",
                bytes, arbi_value
            );

            let expected_value = i128::from_be_bytes(bytes);
            let arbi_value = Arbi::from_be_bytes(&bytes);
            assert_eq!(
                arbi_value, expected_value,
                "Test failed for bytes: {:?}, arbi: {}",
                bytes, arbi_value
            );

            let expected_value = i128::from_ne_bytes(bytes);
            let arbi_value = Arbi::from_ne_bytes(&bytes);
            assert_eq!(
                arbi_value, expected_value,
                "Test failed for bytes: {:?}, arbi: {}",
                bytes, arbi_value
            );
        }
    }

    #[test]
    #[allow(deprecated)]
    fn deprecated_names() {
        for bytes in [&[][..], &[0x70], &[0x90], &[0x70, 0xff], &[0x00, 0x80]] {
            assert_eq!(
                Arbi::from_le_bytes_signed(bytes),
                Arbi::from_le_bytes(bytes)
            );
            assert_eq!(
                Arbi::from_be_bytes_signed(bytes),
                Arbi::from_be_bytes(bytes)
            );
            assert_eq!(
                Arbi::from_ne_bytes_signed(bytes),
                Arbi::from_ne_bytes(bytes)
            );
        }
    }
}
