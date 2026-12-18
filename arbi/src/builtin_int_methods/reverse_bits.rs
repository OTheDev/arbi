use crate::{Arbi, DDigit, Digit};

impl Arbi {
    /// Reverses the order of the bits of the absolute value of the integer,
    /// taken as [`Arbi::size()`] digits.
    ///
    /// The sign remains unchanged.
    ///
    /// # Complexity
    /// \\( O(n) \\)
    #[deprecated(
        since = "0.10.2",
        note = "the result depends on the target's digit size. There is no replacement"
    )]
    pub fn reverse_bits(mut self) -> Self {
        self.reverse_bits_in_place();
        self
    }

    /// Reverses the order of the bits of the absolute value of the integer,
    /// taken as [`Arbi::size()`] digits.
    ///
    /// The sign remains unchanged.
    #[deprecated(
        since = "0.10.2",
        note = "the result depends on the target's digit size. There is no replacement"
    )]
    pub fn reverse_bits_mut(&mut self) {
        self.reverse_bits_in_place();
    }

    /// Reverses the order of the bits of the absolute value of the integer,
    /// taken as [`Arbi::size()`] digits.
    ///
    /// The sign remains unchanged.
    #[deprecated(
        since = "0.10.2",
        note = "the result depends on the target's digit size. There is no replacement"
    )]
    pub fn reverse_bits_ref(&self) -> Self {
        let mut ret = self.clone();
        ret.reverse_bits_in_place();
        ret
    }

    fn reverse_bits_in_place(&mut self) {
        if let Some(value) = self.vec.as_inline() {
            // At most two digits, as one double digit
            let reversed = if self.vec.len() == 2 {
                value.reverse_bits()
            } else {
                (value as Digit).reverse_bits() as DDigit
            };
            self.vec.assign_three([
                reversed as Digit,
                (reversed >> Digit::BITS) as Digit,
                0,
            ]);
            return;
        }
        let digits: &mut [Digit] = &mut self.vec;
        digits.reverse();
        for digit in digits {
            *digit = digit.reverse_bits();
        }
        self.trim();
    }
}

#[cfg(test)]
#[allow(deprecated)]
mod tests {
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::Arbi;
    use crate::{DDigit, Digit};

    #[test]
    #[allow(clippy::unnecessary_cast)] // needed when Digit is 32 bits
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_d = get_uniform_die(Digit::MIN, Digit::MAX);
        let die_dd = get_uniform_die(Digit::MAX as DDigit + 1, DDigit::MAX);

        for _ in 0..i16::MAX {
            let digit = die_d.sample(&mut rng);
            let digit_arbi = Arbi::from(digit);
            assert_eq!(digit_arbi.reverse_bits(), digit.reverse_bits() as u128);

            let ddigit = die_dd.sample(&mut rng);
            let ddigit_arbi = Arbi::from(ddigit);
            assert_eq!(
                ddigit_arbi.reverse_bits(),
                ddigit.reverse_bits() as u128
            );
        }
    }

    #[test]
    #[allow(clippy::unnecessary_cast)] // needed when Digit is 32 bits
    fn boundaries() {
        let zero = Arbi::zero();
        assert_eq!(zero.reverse_bits(), 0_u32.reverse_bits() as u128);

        let a = Arbi::from(Digit::MAX - 1);
        assert_eq!(a.reverse_bits(), (Digit::MAX - 1).reverse_bits() as u128);

        let a = Arbi::from(Digit::MAX);
        assert_eq!(a.reverse_bits(), Digit::MAX.reverse_bits() as u128);

        let a = Arbi::from(Digit::MAX as DDigit + 1);
        assert_eq!(
            a.clone().reverse_bits(),
            (Digit::MAX as DDigit + 1).reverse_bits() as u128
        );

        let a = Arbi::from(DDigit::MAX - 1);
        assert_eq!(a.reverse_bits(), (DDigit::MAX - 1).reverse_bits() as u128);

        let a = Arbi::from(DDigit::MAX);
        assert_eq!(a.reverse_bits(), DDigit::MAX.reverse_bits() as u128);
    }

    #[test]
    fn more_than_two_digits() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(Digit::MIN, Digit::MAX);
        for i in 0..1000 {
            // Top digit of the result is zero every fourth iteration
            let low = if i % 4 == 0 { 0 } else { die.sample(&mut rng) };
            let digits = [low, die.sample(&mut rng), die.sample(&mut rng) | 1];
            let expected = [
                digits[2].reverse_bits(),
                digits[1].reverse_bits(),
                digits[0].reverse_bits(),
            ];
            for negative in [false, true] {
                let a = Arbi::from_slice(&digits, negative);
                let expected = Arbi::from_slice(&expected, negative);
                assert_eq!(a.reverse_bits_ref(), expected);
                let mut b = a.clone();
                b.reverse_bits_mut();
                assert_eq!(b, expected);
                assert_eq!(a.reverse_bits(), expected);
            }
        }
    }
}
