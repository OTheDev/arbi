use crate::to_twos_complement::{ByteOrder, TwosComplement};
use crate::{Arbi, Digit};
use alloc::vec::Vec;

const DIGIT_BYTES: usize = core::mem::size_of::<Digit>();

#[inline]
fn significant_bytes(digit: Digit) -> usize {
    debug_assert!(digit != 0);
    DIGIT_BYTES - (digit.leading_zeros() / 8) as usize
}

impl Arbi {
    fn magnitude_bytes(&self) -> usize {
        match self.vec.last() {
            None => 0,
            Some(&top) => {
                (self.vec.len() - 1) * DIGIT_BYTES + significant_bytes(top)
            }
        }
    }

    fn add_sign_byte(&self) -> bool {
        let (top, lower) = match self.vec.split_last() {
            None => return false,
            Some((&top, lower)) => (top, lower),
        };
        let shift = 8 * (significant_bytes(top) - 1);
        let top_byte = top >> shift;
        if self.is_negative() {
            // |self| > 2^{8k - 1}
            top_byte > 0x80
                || (top_byte == 0x80
                    && (top != top_byte << shift
                        || lower.iter().any(|&digit| digit != 0)))
        } else {
            // self >= 2^{8k - 1}
            top_byte >= 0x80
        }
    }

    fn extend_with_magnitude_le(&self, bytes: &mut Vec<u8>) {
        if let Some((&top, lower)) = self.vec.split_last() {
            for digit in lower {
                bytes.extend_from_slice(&digit.to_le_bytes());
            }
            bytes.extend_from_slice(
                &top.to_le_bytes()[..significant_bytes(top)],
            );
        }
    }

    fn extend_with_magnitude_be(&self, bytes: &mut Vec<u8>) {
        if let Some((&top, lower)) = self.vec.split_last() {
            bytes.extend_from_slice(
                &top.to_be_bytes()[DIGIT_BYTES - significant_bytes(top)..],
            );
            for digit in lower.iter().rev() {
                bytes.extend_from_slice(&digit.to_be_bytes());
            }
        }
    }

    /// Returns the absolute value of this integer as a byte [`Vec`] in
    /// little-endian byte order, without leading zeros.
    ///
    /// Zero is an empty `Vec`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(0x1234567890123456_u64);
    /// assert_eq!(
    ///     a.to_le_bytes_magnitude(),
    ///     0x1234567890123456_u64.to_le_bytes()
    /// );
    ///
    /// assert_eq!(Arbi::from(0x1234).to_le_bytes_magnitude(), [0x34, 0x12]);
    /// assert_eq!(Arbi::from(-0x1234).to_le_bytes_magnitude(), [0x34, 0x12]);
    /// assert!(Arbi::zero().to_le_bytes_magnitude().is_empty());
    /// ```
    ///
    /// ## Complexity
    /// \\( O(n) \\)
    pub fn to_le_bytes_magnitude(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(self.magnitude_bytes());
        self.extend_with_magnitude_le(&mut bytes);
        bytes
    }

    /// Returns the absolute value of this integer as a byte [`Vec`] in
    /// big-endian (network) byte order, without leading zeros.
    ///
    /// Zero is an empty `Vec`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(0x1234567890123456_u64);
    /// assert_eq!(
    ///     a.to_be_bytes_magnitude(),
    ///     0x1234567890123456_u64.to_be_bytes()
    /// );
    ///
    /// assert_eq!(Arbi::from(0x1234).to_be_bytes_magnitude(), [0x12, 0x34]);
    /// assert_eq!(Arbi::from(-0x1234).to_be_bytes_magnitude(), [0x12, 0x34]);
    /// assert!(Arbi::zero().to_be_bytes_magnitude().is_empty());
    /// ```
    ///
    /// ## Complexity
    /// \\( O(n) \\)
    pub fn to_be_bytes_magnitude(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(self.magnitude_bytes());
        self.extend_with_magnitude_be(&mut bytes);
        bytes
    }

    /// Returns the shortest two's complement representation of this integer
    /// as a byte [`Vec`] in little-endian byte order.
    ///
    /// Zero is an empty `Vec`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-0x1234567890123456_i64);
    /// assert_eq!(a.to_le_bytes(), (-0x1234567890123456_i64).to_le_bytes());
    ///
    /// assert_eq!(Arbi::from(-0x70).to_le_bytes(), [0x90]);
    /// // An extra byte holds the sign bit when needed
    /// assert_eq!(Arbi::from(0x90).to_le_bytes(), [0x90, 0x00]);
    /// assert_eq!(Arbi::from(-0x90).to_le_bytes(), [0x70, 0xff]);
    /// assert!(Arbi::zero().to_le_bytes().is_empty());
    ///
    /// // Round trip
    /// let b = Arbi::from(u64::MAX);
    /// assert_eq!(Arbi::from_le_bytes(&b.to_le_bytes()), b);
    /// ```
    ///
    /// ## Complexity
    /// \\( O(n) \\)
    pub fn to_le_bytes(&self) -> Vec<u8> {
        let sign_bytes = usize::from(self.add_sign_byte());
        let mut bytes = Vec::with_capacity(self.magnitude_bytes() + sign_bytes);
        self.extend_with_magnitude_le(&mut bytes);
        bytes.resize(bytes.len() + sign_bytes, 0);
        if self.is_negative() {
            bytes.to_twos_complement(ByteOrder::Le);
        }
        bytes
    }

    /// Returns the shortest two's complement representation of this integer
    /// as a byte [`Vec`] in big-endian (network) byte order.
    ///
    /// Zero is an empty `Vec`.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-0x1234567890123456_i64);
    /// assert_eq!(a.to_be_bytes(), (-0x1234567890123456_i64).to_be_bytes());
    ///
    /// assert_eq!(Arbi::from(-0x70).to_be_bytes(), [0x90]);
    /// // An extra byte holds the sign bit when needed
    /// assert_eq!(Arbi::from(0x90).to_be_bytes(), [0x00, 0x90]);
    /// assert_eq!(Arbi::from(-0x90).to_be_bytes(), [0xff, 0x70]);
    /// assert!(Arbi::zero().to_be_bytes().is_empty());
    ///
    /// // Round trip
    /// let b = Arbi::from(u64::MAX);
    /// assert_eq!(Arbi::from_be_bytes(&b.to_be_bytes()), b);
    /// ```
    ///
    /// ## Complexity
    /// \\( O(n) \\)
    pub fn to_be_bytes(&self) -> Vec<u8> {
        let sign_bytes = usize::from(self.add_sign_byte());
        let mut bytes = Vec::with_capacity(self.magnitude_bytes() + sign_bytes);
        bytes.resize(sign_bytes, 0);
        self.extend_with_magnitude_be(&mut bytes);
        if self.is_negative() {
            bytes.to_twos_complement(ByteOrder::Be);
        }
        bytes
    }

    /// Returns the absolute value of this integer as a byte [`Vec`] in native
    /// byte order, without leading zeros.
    ///
    /// See [`Arbi::to_le_bytes_magnitude()`] and
    /// [`Arbi::to_be_bytes_magnitude()`].
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(0x1234567890123456_i64);
    /// assert_eq!(
    ///     a.to_ne_bytes_magnitude(),
    ///     0x1234567890123456_i64.to_ne_bytes()
    /// );
    /// ```
    pub fn to_ne_bytes_magnitude(&self) -> Vec<u8> {
        if cfg!(target_endian = "big") {
            self.to_be_bytes_magnitude()
        } else {
            self.to_le_bytes_magnitude()
        }
    }

    /// Returns the shortest two's complement representation of this integer
    /// as a byte [`Vec`] in native byte order.
    ///
    /// See [`Arbi::to_le_bytes()`] and [`Arbi::to_be_bytes()`].
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(-0x1234567890123456_i64);
    /// assert_eq!(a.to_ne_bytes(), (-0x1234567890123456_i64).to_ne_bytes());
    /// ```
    pub fn to_ne_bytes(&self) -> Vec<u8> {
        if cfg!(target_endian = "big") {
            self.to_be_bytes()
        } else {
            self.to_le_bytes()
        }
    }

    /// Deprecated name for [`Arbi::to_le_bytes()`].
    #[deprecated(
        since = "0.10.0",
        note = "use `to_le_bytes()`, which now has these semantics"
    )]
    pub fn to_le_bytes_signed(&self) -> Vec<u8> {
        self.to_le_bytes()
    }

    /// Deprecated name for [`Arbi::to_be_bytes()`].
    #[deprecated(
        since = "0.10.0",
        note = "use `to_be_bytes()`, which now has these semantics"
    )]
    pub fn to_be_bytes_signed(&self) -> Vec<u8> {
        self.to_be_bytes()
    }

    /// Deprecated name for [`Arbi::to_ne_bytes()`].
    #[deprecated(
        since = "0.10.0",
        note = "use `to_ne_bytes()`, which now has these semantics"
    )]
    pub fn to_ne_bytes_signed(&self) -> Vec<u8> {
        self.to_ne_bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    extern crate std;
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use crate::{DDigit, SDDigit, SDigit};
    use alloc::vec;

    fn reference_unsigned(le_bytes: &[u8]) -> Arbi {
        let mut value = Arbi::zero();
        for &byte in le_bytes.iter().rev() {
            value <<= 8_u32;
            value += byte;
        }
        value
    }

    fn reference_signed(le_bytes: &[u8]) -> Arbi {
        let mut value = reference_unsigned(le_bytes);
        if le_bytes.last().map_or(false, |&b| b & 0x80 != 0) {
            value -= Arbi::one() << (8 * le_bytes.len());
        }
        value
    }

    fn check_unsigned(x: &Arbi) {
        let magnitude = x.clone().abs();
        let le = x.to_le_bytes_magnitude();
        let mut be = x.to_be_bytes_magnitude();

        be.reverse();
        assert_eq!(le, be, "{}", x);
        be.reverse();

        assert_eq!(reference_unsigned(&le), magnitude);
        assert_eq!(Arbi::from_le_bytes_magnitude(&le), magnitude);
        assert_eq!(Arbi::from_be_bytes_magnitude(&be), magnitude);

        assert_ne!(le.last(), Some(&0));
        assert_eq!(le.len() as u128, (x.size_bits() + 7) / 8);
        assert_eq!(le.capacity(), le.len());
        assert_eq!(be.capacity(), be.len());

        let ne = x.to_ne_bytes_magnitude();
        assert_eq!(ne, if cfg!(target_endian = "big") { be } else { le });
        assert_eq!(Arbi::from_ne_bytes_magnitude(&ne), magnitude);
    }

    fn check_signed(x: &Arbi) {
        let le = x.to_le_bytes();
        let mut be = x.to_be_bytes();

        be.reverse();
        assert_eq!(le, be, "{}", x);
        be.reverse();

        assert_eq!(&reference_signed(&le), x);
        assert_eq!(&Arbi::from_le_bytes(&le), x);
        assert_eq!(&Arbi::from_be_bytes(&be), x);

        if x.is_zero() {
            assert!(le.is_empty());
        } else {
            let shorter = &le[..le.len() - 1];
            assert!(
                shorter.is_empty() || &reference_signed(shorter) != x,
                "{}",
                x
            );
        }
        assert_eq!(le.capacity(), le.len());
        assert_eq!(be.capacity(), be.len());

        let ne = x.to_ne_bytes();
        assert_eq!(ne, if cfg!(target_endian = "big") { be } else { le });
        assert_eq!(&Arbi::from_ne_bytes(&ne), x);
    }

    fn check(x: &Arbi) {
        check_unsigned(x);
        check_signed(x);
    }

    #[test]
    fn known_values() {
        let cases: &[(i64, &[u8], &[u8])] = &[
            (0, &[], &[]),
            (0x70, &[0x70], &[0x70]),
            (-0x70, &[0x70], &[0x90]),
            (0x90, &[0x90], &[0x90, 0x00]),
            (-0x90, &[0x90], &[0x70, 0xff]),
            (0x1234, &[0x34, 0x12], &[0x34, 0x12]),
            (-0x1234, &[0x34, 0x12], &[0xcc, 0xed]),
            (0xabcd, &[0xcd, 0xab], &[0xcd, 0xab, 0x00]),
            (-0xabcd, &[0xcd, 0xab], &[0x33, 0x54, 0xff]),
            (-0x800000, &[0x00, 0x00, 0x80], &[0x00, 0x00, 0x80]),
            (-0x800001, &[0x01, 0x00, 0x80], &[0xff, 0xff, 0x7f, 0xff]),
            (0xc0ffee, &[0xee, 0xff, 0xc0], &[0xee, 0xff, 0xc0, 0x00]),
            (-0xc0ffee, &[0xee, 0xff, 0xc0], &[0x12, 0x00, 0x3f, 0xff]),
            (
                i64::MAX,
                &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f],
                &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f],
            ),
            (
                i64::MIN,
                &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
                &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
            ),
        ];
        for (value, unsigned, signed) in cases {
            let x = Arbi::from(*value);
            assert_eq!(x.to_le_bytes_magnitude(), *unsigned, "{}", value);
            assert_eq!(x.to_le_bytes(), *signed, "{}", value);
            let mut be = x.to_be_bytes_magnitude();
            be.reverse();
            assert_eq!(be, *unsigned, "{}", value);
            let mut be = x.to_be_bytes();
            be.reverse();
            assert_eq!(be, *signed, "{}", value);
        }
    }

    #[test]
    fn boundaries() {
        let mut values = vec![
            Arbi::zero(),
            Arbi::from(SDigit::MIN),
            Arbi::from(SDigit::MAX),
            Arbi::from(Digit::MAX),
            -Arbi::from(Digit::MAX),
            Arbi::from(SDDigit::MIN),
            Arbi::from(SDDigit::MAX),
            Arbi::from(DDigit::MAX),
            -Arbi::from(DDigit::MAX),
        ];
        for shift in 0..=(5 * Digit::BITS) {
            let power = Arbi::one() << shift;
            for delta in -2..=2_i32 {
                let value: Arbi = &power + delta;
                values.push(-value.clone());
                values.push(value);
            }
        }
        for value in &values {
            check(value);
        }
    }

    #[test]
    fn random() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..5000 {
            let x = random_arbi(rng.gen_range(0..=5 * Digit::BITS as usize));
            check(&x);
            check(&-x);
        }
    }

    #[test]
    fn signed_length_at_byte_boundaries() {
        for k in 1..=(4 * DIGIT_BYTES + 1) {
            let half: Arbi = Arbi::one() << (8 * k - 1);
            let max: Arbi = &half - Arbi::one();
            let min: Arbi = -half.clone();
            assert_eq!(max.to_le_bytes().len(), k);
            assert_eq!(min.to_le_bytes().len(), k);
            assert_eq!(max.to_be_bytes().len(), k);
            assert_eq!(min.to_be_bytes().len(), k);
            let above: Arbi = half;
            let below: Arbi = min - Arbi::one();
            assert_eq!(above.to_le_bytes().len(), k + 1);
            assert_eq!(below.to_le_bytes().len(), k + 1);
            assert_eq!(above.to_be_bytes().len(), k + 1);
            assert_eq!(below.to_be_bytes().len(), k + 1);
        }
    }

    #[test]
    fn agrees_with_primitive_integers() {
        fn extend(le: &[u8], fill: u8) -> [u8; 16] {
            let mut buf = [fill; 16];
            assert!(le.len() <= 16);
            buf[..le.len()].copy_from_slice(le);
            buf
        }

        let (mut rng, _) = get_seedable_rng();
        let mut signed = vec![
            0,
            1,
            -1,
            i128::MIN,
            i128::MAX,
            i64::MIN as i128,
            i64::MAX as i128,
            u64::MAX as i128,
            -(u64::MAX as i128),
            i32::MIN as i128,
            u32::MAX as i128,
        ];
        let mut unsigned = vec![0, 1, u128::MAX, u64::MAX as u128];
        for _ in 0..5000 {
            signed.push(rng.gen::<i128>() >> rng.gen_range(0..128));
            unsigned.push(rng.gen::<u128>() >> rng.gen_range(0..128));
        }

        for v in signed {
            let a = Arbi::from(v);
            let fill = if v < 0 { 0xff } else { 0x00 };
            let le = a.to_le_bytes();
            assert_eq!(extend(&le, fill), v.to_le_bytes(), "{}", v);
            let mut be = a.to_be_bytes();
            be.reverse();
            assert_eq!(extend(&be, fill), v.to_le_bytes(), "{}", v);
        }
        for v in unsigned {
            let a = Arbi::from(v);
            let le = a.to_le_bytes_magnitude();
            assert_eq!(extend(&le, 0), v.to_le_bytes(), "{}", v);
            let mut be = a.to_be_bytes_magnitude();
            be.reverse();
            assert_eq!(extend(&be, 0), v.to_le_bytes(), "{}", v);
        }
    }

    #[test]
    #[allow(deprecated)]
    fn deprecated_names() {
        for v in [0_i64, 0x70, -0x70, 0x90, -0x90, i64::MIN, i64::MAX] {
            let x = Arbi::from(v);
            assert_eq!(x.to_le_bytes_signed(), x.to_le_bytes());
            assert_eq!(x.to_be_bytes_signed(), x.to_be_bytes());
            assert_eq!(x.to_ne_bytes_signed(), x.to_ne_bytes());
        }
    }
}
