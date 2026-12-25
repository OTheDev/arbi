//! The `arbi!()` macro plus the compile-time parser underlying it.

use crate::digits::Digits;
use crate::from_string::configs::BASE_MBS;
use crate::{Arbi, DDigit, Digit};

/// digits[..len] the magnitude
pub struct Literal<const N: usize> {
    digits: [Digit; N],
    len: usize,
    neg: bool,
}

impl<const N: usize> Literal<N> {
    /// Return the integer.
    #[inline]
    pub fn to_arbi(&self) -> Arbi {
        Arbi::from_parts(
            Digits::from_slice_with_spare(&self.digits[..self.len], 0),
            self.neg,
        )
    }

    /// Magnitude must be < 2^64.
    pub const fn to_inline(&self) -> Arbi {
        const SIZE_OF_U64: usize = (u64::BITS / Digit::BITS) as usize;
        #[allow(clippy::assertions_on_constants)]
        const _: () = assert!(SIZE_OF_U64 <= Digits::INLINE_CAPACITY);

        if self.len > SIZE_OF_U64 {
            panic!(
                "arbi!(const ..): the magnitude of a constant must be less \
                 than 2^64; use arbi!(..) without `const`"
            );
        }
        let mut buf = [0; Digits::INLINE_CAPACITY];
        let mut i = 0;
        while i < self.len {
            buf[i] = self.digits[i];
            i += 1;
        }
        Arbi {
            vec: Digits::from_inline_parts(buf, self.len, self.neg),
        }
    }
}

struct Scan {
    /// Index of first nonzero digit. Will = end if no first nonzero digit,
    /// in which case the integer is zero.
    start: usize,
    /// Index one after the last digit, exclusive end.
    /// In between start and end, nondigits are treated as separators.
    end: usize,
    /// Number of digits from `start` to `end`.
    count: usize,
    /// Number of zeros to append to those digits (from a decimal exponent).
    /// Zero if `count` is.
    zeros: usize,
    radix: u32,
    neg: bool,
}

/// Value of `c` as a digit (`0-9` maps to 0-9, `a-z` maps to 10-35).
/// Returns `u32::MAX` if `c` does not map to a digit in [0, 35].
const fn base_digit(c: u8) -> u32 {
    if c.is_ascii_digit() {
        (c - b'0') as u32
    } else if c.is_ascii_alphabetic() {
        10 + (c.to_ascii_lowercase() - b'a') as u32
    } else {
        u32::MAX
    }
}

/// Exp. of a decimal literal. The literal equals its other digits times
/// 10^value or 10^(-value) if negative.
struct Exponent {
    negative: bool,
    /// Saturates at usize::MAX.
    value: usize,
}

/// Read the exponent `s[i..]`. That is, the stuff that comes after the `e`
/// of a literal like `19e3`.
const fn scan_exponent(s: &[u8], mut i: usize) -> Exponent {
    let negative = i < s.len() && s[i] == b'-';
    if negative || (i < s.len() && s[i] == b'+') {
        i += 1;
    }
    let mut value: usize = 0;
    let mut any = false;
    while i < s.len() {
        let c = s[i];
        i += 1;
        if c == b'_' {
            continue;
        }
        if !c.is_ascii_digit() {
            panic!(
                "arbi!: invalid digit in integer literal (type suffixes are \
                 not accepted)"
            );
        }
        any = true;
        value = match value.checked_mul(10) {
            Some(x) => x.saturating_add((c - b'0') as usize),
            None => usize::MAX,
        };
    }
    if !any {
        panic!("arbi!: expected an integer literal");
    }
    Exponent { negative, value }
}

const fn skip_continuation(s: &[u8], mut i: usize, end: usize) -> usize {
    i += 1;
    if i < end && s[i] == b'\r' {
        i += 1;
    }
    if i == end || s[i] != b'\n' {
        panic!(
            "arbi!: the only escape accepted in a string is a `\\` at the end \
             of a line"
        );
    }
    while i < end && matches!(s[i], b' ' | b'\t' | b'\n' | b'\r') {
        i += 1;
    }
    i
}

/// Validate the literal and locate its digits.
///
/// If `token`, then `radix` is ignored and `s` is either:
///
/// - an integer literal with an optional `0x`, `0o` or `0b` prefix followed by
///   digits and `_` separators;
/// - a decimal literal with an exponent, such as `1e100` or `1.5E3` (whose
///   value is an integer); or
/// - a string literal, holding what `Arbi::from_str()` accepts. It may be
///   continued on another line with a `\` at the end of a line.
///
/// If not `token`, `s` is what `Arbi::from_str_radix(s, radix)` accepts.
const fn scan(s: &[u8], radix: u32, token: bool) -> Scan {
    let mut i = 0;
    let mut end = s.len();
    let mut neg = false;
    let mut quoted = false;
    let mut radix = radix;
    if token && !s.is_empty() && s[0] == b'"' {
        if s.len() < 2 || s[end - 1] != b'"' {
            // A string literal with a suffix
            panic!("arbi!: expected an integer literal or a string literal");
        }
        quoted = true;
        radix = 10;
        i = 1;
        end -= 1;
        while i < end && s[i] == b'\\' {
            i = skip_continuation(s, i, end);
        }
    } else if token {
        radix = match s {
            [b'0', b'x', ..] => 16,
            [b'0', b'o', ..] => 8,
            [b'0', b'b', ..] => 2,
            _ => 10,
        };
        if radix != 10 {
            i = 2;
        }
    } else if radix < 2 || radix > 36 {
        panic!("arbi!: `radix` is not an integer in [2, 36]");
    }
    // What is in a string, with or without quotes
    let string = quoted || !token;
    let empty = i == end;
    if string && !empty {
        neg = s[i] == b'-';
        if neg || s[i] == b'+' {
            i += 1;
        }
    }

    let mut start = end;
    let mut count = 0;
    let mut zeros = 0;
    let mut any = false;
    let mut point = false;
    let mut exponent = None;
    let mut after_point: usize = 0;
    while i < end {
        let c = s[i];
        if !string && c == b'_' {
            if i == 0 {
                // An identifier
                panic!("arbi!: expected an integer literal");
            }
            i += 1;
            continue;
        }
        if !string && radix == 10 && c == b'.' {
            point = true;
            i += 1;
            continue;
        }
        if !string && radix == 10 && any && (c == b'e' || c == b'E') {
            exponent = Some(scan_exponent(s, i + 1));
            end = i;
            break;
        }
        if quoted && c == b'\\' {
            // A string continued on the next line
            i = skip_continuation(s, i, end);
            continue;
        }
        if base_digit(c) >= radix {
            if string {
                panic!("arbi!: invalid digit found for the provided radix");
            }
            if any {
                panic!(
                    "arbi!: invalid digit in integer literal (type suffixes \
                     are not accepted)"
                );
            }
            panic!("arbi!: expected an integer literal");
        }
        any = true;
        if point {
            after_point += 1;
        }
        if count != 0 || c != b'0' {
            if count == 0 {
                start = i;
            }
            count += 1;
        }
        i += 1;
    }
    if !any {
        if !string {
            panic!("arbi!: expected an integer literal");
        }
        if empty {
            panic!("arbi!: the provided string is empty");
        }
        panic!("arbi!: invalid digit found for the provided radix");
    }
    match exponent {
        None => {
            if point {
                panic!("arbi!: expected an integer literal, found a float");
            }
        }
        Some(_) if count == 0 => {}
        Some(Exponent {
            negative: false,
            value,
        }) if value >= after_point => zeros = value - after_point,
        Some(Exponent { negative, value }) => {
            let mut excess = if negative {
                after_point.saturating_add(value)
            } else {
                after_point - value
            };
            while excess > 0 {
                end -= 1;
                match s[end] {
                    b'0' => {
                        count -= 1;
                        excess -= 1;
                    }
                    b'1'..=b'9' => panic!(
                        "arbi!: the value of the literal is not an integer"
                    ),
                    // Separator or decimal point
                    _ => {}
                }
            }
        }
    }

    if count == 0 {
        start = end;
    }

    Scan {
        start,
        end,
        count,
        zeros,
        radix,
        neg,
    }
}

/// Return a number of digits sufficient to hold the magnitude of the literal.
/// This will be the exact number or one over.
pub const fn capacity(s: &str, radix: u32, token: bool) -> usize {
    let scan = scan(s.as_bytes(), radix, token);
    if scan.count == 0 {
        return 0;
    }
    match scan.count.checked_add(scan.zeros) {
        Some(count) => {
            Arbi::size_with_size_base_maybe_over_by_one(scan.radix, count)
        }
        None => panic!("arbi!: the exponent is too large"),
    }
}

/// Parse the literal.
pub const fn parse<const N: usize>(
    s: &str,
    radix: u32,
    token: bool,
    negate: bool,
) -> Literal<N> {
    let s = s.as_bytes();
    let scan = scan(s, radix, token);
    if negate && token && s[0] == b'"' {
        panic!(
            "arbi!: the sign of a string goes inside it, as in arbi!(\"-1\")"
        );
    }
    let radix = scan.radix;
    let mut digits: [Digit; N] = [0; N];

    if radix.is_power_of_two() {
        // As in `Arbi::str_radix_algo_pow2()`, each base-`radix` digit is a
        // group of bits, gathered from the least significant into `digit`
        // until it is full. (There is no exponent in these bases.)
        let bits_in_base_digit = radix.trailing_zeros();
        let mut shift = 0;
        let mut digit: Digit = 0;
        let mut len = 0;
        let mut i = scan.end;
        let mut remaining = scan.count;
        while remaining > 0 {
            i -= 1;
            let d = base_digit(s[i]);
            if d >= radix {
                continue;
            }
            remaining -= 1;
            let d = d as Digit;
            digit |= d << shift;
            shift += bits_in_base_digit;
            if Digit::BITS <= shift {
                digits[len] = digit;
                len += 1;
                shift -= Digit::BITS;
                // The bits of `d` that did not fit (none if `shift` is zero)
                digit = d >> (bits_in_base_digit - shift);
            }
        }
        if digit != 0 {
            digits[len] = digit;
        }
    } else {
        let max_batch_size = BASE_MBS[radix as usize].mbs;
        let mut len = 0;
        let mut i = scan.start;
        let mut in_text = scan.count;
        let mut remaining = scan.count + scan.zeros;
        while remaining > 0 {
            let mut batch_size = remaining % max_batch_size;
            if batch_size == 0 {
                batch_size = max_batch_size;
            }
            remaining -= batch_size;

            // batch < multiplier = radix^(batch_size) <= Digit::MAX
            let (mut batch, mut multiplier): (Digit, Digit) = (0, 1);
            while batch_size > 0 {
                let mut d = 0;
                if in_text > 0 {
                    d = base_digit(s[i]);
                    i += 1;
                    if d >= radix {
                        continue;
                    }
                    in_text -= 1;
                }
                batch = batch * radix as Digit + d as Digit;
                multiplier *= radix as Digit;
                batch_size -= 1;
            }

            // digits = digits * multiplier + batch
            let mut carry = batch as DDigit;
            let mut j = 0;
            while j < len {
                carry += digits[j] as DDigit * multiplier as DDigit;
                digits[j] = carry as Digit;
                carry >>= Digit::BITS;
                j += 1;
            }
            if carry != 0 {
                digits[len] = carry as Digit;
                len += 1;
            }
        }
    }

    let mut len = N;
    while len > 0 && digits[len - 1] == 0 {
        len -= 1;
    }

    Literal {
        digits,
        len,
        neg: (scan.neg != negate) && len != 0,
    }
}

/// Construct an [`Arbi`] integer from a literal that is validated and
/// converted to the integer's internal representation at compile time.
///
/// An invalid literal is a compile error and no parsing happens when the
/// program runs. The result is built from digits stored in the program. Memory
/// is allocated (at runtime) only if the integer is too large to be stored
/// inline.
///
/// # Integer literals
/// `arbi!(literal)` and `arbi!(-literal)` take an integer literal written as in
/// Rust, of any size: decimal, or with a `0x`, `0o`, or `0b` prefix, and with
/// `_` as an optional separator. Type suffixes, as in `1u8`, are not accepted.
///
/// A decimal literal can have an exponent, as in the output of the
/// [`LowerExp`](core::fmt::LowerExp) and [`UpperExp`](core::fmt::UpperExp)
/// implementations, provided that its value is an integer. For example,
/// `1.5e3` and `2500e-2` are permitted, but `1.5e0` is not.
///
/// ```
/// use arbi::{arbi, Arbi};
///
/// let a = arbi!(1569275433846670190958947355801916604025588861116008628224);
/// let b = arbi!(-0xc0ff_ee00_0000_0000_0000_0000_0000_0000_0000);
/// let c = arbi!(1_000_000);
/// let d = arbi!(1e100);
/// let e = arbi!(-1.25E3);
///
/// assert_eq!(a, Arbi::from(1) << 190_u32);
/// assert_eq!(b, -(Arbi::from(0xc0ffee) << 120_u32));
/// assert_eq!(c, 1000000);
/// assert_eq!(format!("{:e}", d), "1e100");
/// assert_eq!(e, -1250);
/// ```
///
/// # Strings
/// `arbi!(string, radix)` accepts the same as what [`Arbi::from_str_radix()`]
/// accepts, namely, a string consisting of an optional `+` or `-` sign
/// followed by one or more base-`radix` digits, for a radix in \\( [2, 36] \\).
/// Both arguments can be any constant expressions.
///
/// `arbi!(string)`, with a string literal and no radix, is in base 10, like
/// the [`FromStr`](core::str::FromStr) implementation.
///
/// Strings can be continued on another line with a `\` at the end of a line.
/// Anything other than a string literal, such as the name of a constant, needs
/// the radix.
///
/// ```
/// use arbi::{arbi, Arbi};
///
/// let a = arbi!("-zz", 36);
/// assert_eq!(a, -1295);
///
/// let b = arbi!("-987654321");
/// assert_eq!(b, -987654321);
///
/// // A long literal can be split over several lines
/// let c = arbi!(
///     "115792089237316195423570985008687907853\
///      269984665640564039457584007913129639936"
/// );
/// assert_eq!(c, Arbi::from(1) << 256_u32);
///
/// let p = arbi!(
///     "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff\
///      fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5b",
///     16
/// );
/// assert_eq!(p, (Arbi::from(1) << 512_u32) - 0x1a5);
/// ```
///
/// # Constants
/// `arbi!(const ..)` takes the same arguments and can be used to initialize a
/// `const` or `static` item (or anywhere else). The magnitude of the integer
/// must be less than \\( 2^{64} \\), on every target. Such integers are stored
/// without a memory allocation.
///
/// ```
/// use arbi::{arbi, Arbi};
///
/// const MASK: Arbi = arbi!(const 0xff00_ff00_ff00_ff00);
/// const LIMIT: Arbi = arbi!(const -1e12);
///
/// assert_eq!(MASK, 0xff00ff00ff00ff00_u64);
/// assert_eq!(LIMIT, -1000000000000_i64);
/// ```
///
/// # Limits
/// The literal is converted by the compiler's constant evaluator, which
/// restricts how long an evaluation may run. Literals of a thousand decimal
/// digits, or ten thousand hexadecimal digits, are within the limit of every
/// supported compiler. Rust 1.72 and later accept several times as many.
/// For anything larger, use [`Arbi::from_str_radix()`] or
/// [`Arbi::from_str_base()`].
///
/// # Compile errors
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!(123z); // invalid digit
/// ```
///
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!(1u8); // type suffix
/// ```
///
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!("12345", 5); // 5 is not a base-5 digit
/// ```
///
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!("zz", 37); // invalid radix
/// ```
///
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!(1.5e0); // not an integer
/// ```
///
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!("0xff"); // a string holds digits only
/// ```
///
/// ```compile_fail
/// # use arbi::arbi;
/// let a = arbi!(_42); // an identifier, not a literal
/// ```
///
/// ```compile_fail
/// # use arbi::{arbi, Arbi};
/// // Too large to be a constant
/// const A: Arbi = arbi!(const 0x1_0000_0000_0000_0000);
/// ```
#[macro_export]
macro_rules! arbi {
    (@literal $s:expr, $radix:expr, $token:expr, $negate:expr) => {
        const __ARBI_CAPACITY: ::core::primitive::usize =
            $crate::__private::capacity($s, $radix, $token);
        const __ARBI_LITERAL: $crate::__private::Literal<__ARBI_CAPACITY> =
            $crate::__private::parse::<__ARBI_CAPACITY>(
                $s, $radix, $token, $negate,
            );
    };
    (@const $s:expr, $radix:expr, $token:expr, $negate:expr) => {{
        $crate::arbi!(@literal $s, $radix, $token, $negate);
        const __ARBI_CONSTANT: $crate::Arbi = __ARBI_LITERAL.to_inline();
        __ARBI_CONSTANT
    }};
    (@value $s:expr, $radix:expr, $token:expr, $negate:expr) => {{
        $crate::arbi!(@literal $s, $radix, $token, $negate);
        $crate::__private::Literal::to_arbi(&__ARBI_LITERAL)
    }};
    (const $literal:tt) => {
        $crate::arbi!(@const ::core::stringify!($literal), 0, true, false)
    };
    (const - $literal:tt) => {
        $crate::arbi!(@const ::core::stringify!($literal), 0, true, true)
    };
    (const $s:expr, $radix:expr $(,)?) => {
        $crate::arbi!(@const $s, $radix, false, false)
    };
    ($literal:tt) => {
        $crate::arbi!(@value ::core::stringify!($literal), 0, true, false)
    };
    (- $literal:tt) => {
        $crate::arbi!(@value ::core::stringify!($literal), 0, true, true)
    };
    ($s:expr, $radix:expr $(,)?) => {
        $crate::arbi!(@value $s, $radix, false, false)
    };
}

#[cfg(test)]
mod tests {
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{Arbi, DDigit, Digit, Pow};
    use alloc::format;
    use alloc::string::{String, ToString};

    const ZERO: Arbi = arbi!(const 0);
    const MINUS_ZERO: Arbi = arbi!(const -0);
    const SMALL: Arbi = arbi!(const 0xd06f_00d5);
    const NEGATIVE: Arbi = arbi!(const - 4294967297);
    const LARGEST: Arbi = arbi!(const 18446744073709551615);
    const BASE_36: Arbi = arbi!(const "-zz", 36);
    static IN_STATIC: Arbi = arbi!(const 0b110_0101);

    #[test]
    fn constants() {
        assert_eq!(ZERO, 0);
        assert!(!MINUS_ZERO.is_negative());
        assert_eq!(MINUS_ZERO, 0);
        assert_eq!(SMALL, 0xd06f00d5_u32);
        assert_eq!(NEGATIVE, -4294967297_i64);
        assert_eq!(LARGEST, u64::MAX);
        assert_eq!(BASE_36, -1295);
        assert_eq!(IN_STATIC, 101);
        for x in [ZERO, MINUS_ZERO, SMALL, NEGATIVE, LARGEST, BASE_36] {
            assert_eq!(x.capacity(), crate::digits::Digits::INLINE_CAPACITY);
        }
    }

    #[test]
    fn exponents() {
        const C: Arbi = arbi!(const -1.5e3);
        assert_eq!(C, -1500);
        assert_eq!(arbi!(1e0), 1);
        assert_eq!(arbi!(1e3), 1000);
        assert_eq!(arbi!(-1E3), -1000);
        assert_eq!(arbi!(1e+3), 1000);
        assert_eq!(arbi!(1e-0), 1);
        assert_eq!(arbi!(1_2e0_3_), 12000);
        assert_eq!(arbi!(1.5e1), 15);
        assert_eq!(arbi!(1.50e2), 150);
        assert_eq!(arbi!(0.001e3), 1);
        assert_eq!(arbi!(00.0125E6), 12500);
        assert_eq!(arbi!(123.456e3), 123456);
        assert_eq!(arbi!(0e5), 0);
        assert_eq!(arbi!(0.0e1), 0);
        assert!(!arbi!(-0e5).is_negative());
        assert_eq!(arbi!(0e340282366920938463463374607431768211456), 0);
        assert_eq!(arbi!(0e-340282366920938463463374607431768211456), 0);
        assert_eq!(arbi!(0.00e-5), 0);
        assert_eq!(arbi!(1.50e1), 15);
        assert_eq!(arbi!(1.500_0e1), 15);
        assert_eq!(arbi!(1000e-3), 1);
        assert_eq!(arbi!(-2500e-2), -25);
        assert_eq!(arbi!(12_300.00e-2), 123);
        assert_eq!(arbi!(100.0e-0), 100);
        assert_eq!(arbi!(1e_1), 10);
        assert_eq!(format!("{:.5e}", arbi!(1.20000e1)), "1.20000e1");
        assert_eq!(arbi!(1e19), 10000000000000000000_u64);
        assert_eq!(arbi!(1e20), Arbi::from(10).pow(20_usize));
        assert_eq!(arbi!(-1e100), -Arbi::from(10).pow(100_usize));
        assert_eq!(
            arbi!(1.569275433846670190958947355801e45),
            arbi!(1569275433846670190958947355801000000000000000)
        );
        for exp in 0..120_usize {
            let x = Arbi::from(987654321_u32) * Arbi::from(10).pow(exp);
            check(&format!("987.654321e{}", exp + 6), 0, true, &x);
            check(&format!("0_987654321E+{}", exp), 0, true, &x);
            let zeros = "0".repeat(exp);
            check(&format!("987654321{}e0", zeros), 0, true, &x);
            check(&format!("987654321.{}e{}", zeros, exp), 0, true, &x);
            check(&format!("9876543210{}.0e-1", zeros), 0, true, &x);
            let y = Arbi::from(987654321_u32);
            check(&format!("987654321{}e-{}", zeros, exp), 0, true, &y);
            check(&format!("987654321.{}0e-0", zeros), 0, true, &y);
        }
        assert_eq!(format!("{:e}", arbi!(1.2345e10)), "1.2345e10");
        assert_eq!(format!("{:E}", arbi!(-1.2345E10)), "-1.2345E10");
    }

    #[test]
    fn string_literals() {
        const C: Arbi = arbi!(const "-42");
        assert_eq!(C, -42);
        assert_eq!(arbi!("0"), 0);
        assert_eq!(arbi!("-0"), 0);
        assert_eq!(arbi!("+123"), 123);
        assert_eq!(arbi!("-00123"), -123);
        assert_eq!(
            arbi!("340282366920938463463374607431768211456"),
            Arbi::from(u128::MAX) + 1
        );
        assert_eq!(
            arbi!(
                "-3402823669209384\
                 63463374607431768211456"
            ),
            arbi!(-340282366920938463463374607431768211456)
        );
        check("\"12\\\r\n \t34\"", 10, true, &Arbi::from(1234));
    }

    #[test]
    fn integer_literals() {
        assert_eq!(arbi!(0), 0);
        assert_eq!(arbi!(-0), 0);
        assert!(!arbi!(-0).is_negative());
        assert_eq!(arbi!(000), 0);
        assert_eq!(arbi!(0x0), 0);
        assert_eq!(arbi!(0b0_0), 0);
        assert_eq!(arbi!(7), 7);
        assert_eq!(arbi!(-7), -7);
        assert_eq!(arbi!(0007), 7);
        assert_eq!(arbi!(1_000_000), 1000000);
        assert_eq!(arbi!(1__0_), 10);
        assert_eq!(arbi!(0x_b7), 183);
        assert_eq!(arbi!(0x7F3a_9bE1), 0x7f3a9be1_u32);
        assert_eq!(arbi!(-0o1750), -1000);
        assert_eq!(arbi!(0b1011_0010), 178);
        assert_eq!(arbi!(0xe), 14);
        assert_eq!(arbi!(0x2e7), 0x2e7);
        assert_eq!(arbi!(340282366920938463463374607431768211455), u128::MAX);
        assert_eq!(arbi!(-170141183460469231731687303715884105728), i128::MIN);
        assert_eq!(
            arbi!(340282366920938463463374607431768211456),
            Arbi::from(u128::MAX) + 1
        );
        assert_eq!(
            arbi!(-0x5_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000),
            -(Arbi::from(5) << 160_u32)
        );
        assert_eq!(
            arbi!(0o1_000000000000000000000000000000000000000000000),
            Arbi::from(1) << 135_u32
        );
        assert_eq!(
            arbi!(0b1_00000000000000000000000000000000_00000000000000000000000000000000_0),
            Arbi::from(1) << 65_u32
        );
    }

    #[test]
    fn strings() {
        const S: &str = "-633825300114114700748351602688";
        const RADIX: u32 = 10;
        assert_eq!(arbi!(S, RADIX), Arbi::from_str_radix(S, 10).unwrap());
        assert_eq!(arbi!("0", 7), 0);
        assert_eq!(arbi!("-0", 7), 0);
        assert!(!arbi!("-000", 36).is_negative());
        assert_eq!(arbi!("+1101", 2), 13);
        assert_eq!(arbi!("-zZ", 36,), -1295);
        assert_eq!(
            arbi!(concat!("1", "000000000000000000000000000000000000000"), 10),
            Arbi::from(10).pow(39_usize)
        );
        assert_eq!(
            arbi!(
                "Arbitrary\
                 Precision\
                 Integer",
                36
            ),
            Arbi::from_str_radix("arbitraryprecisioninteger", 36).unwrap()
        );
    }

    #[test]
    fn inline_values_need_no_allocation() {
        let max = arbi!("-ffffffffffffffff", 16);
        assert_eq!(max.capacity(), crate::digits::Digits::INLINE_CAPACITY);
        assert_eq!(max, -Arbi::from(u64::MAX));
    }

    #[test]
    fn heap_values_are_allocated_exactly() {
        let x = arbi!(0x7_00000000_00000000_00000000_00000000_00000000);
        assert_eq!(x.size(), x.capacity());
    }

    fn check(s: &str, radix: u32, token: bool, expected: &Arbi) {
        let capacity = super::capacity(s, radix, token);
        macro_rules! with_capacity {
            ($($n:literal)*) => {
                match capacity {
                    $($n => {
                        super::parse::<$n>(s, radix, token, false).to_arbi()
                    })*
                    _ => panic!("capacity {} is not covered", capacity),
                }
            };
        }
        let actual = with_capacity!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16);
        assert_eq!(&actual, expected, "{} (radix {})", s, radix);
        assert!(
            capacity == actual.size() || capacity == actual.size() + 1,
            "{} (radix {})",
            s,
            radix
        );
    }

    #[test]
    fn parses_what_to_string_radix_gives() {
        let (mut rng, _) = get_seedable_rng();
        let digit_die = get_uniform_die(Digit::MIN, Digit::MAX);
        let ddigit_die = get_uniform_die(DDigit::MIN, DDigit::MAX);
        let size_die = get_uniform_die(0_usize, 7);

        for _ in 0..500 {
            let mut x = Arbi::from(ddigit_die.sample(&mut rng));
            for _ in 0..size_die.sample(&mut rng) {
                x <<= Digit::BITS;
                x += digit_die.sample(&mut rng);
            }
            for y in [x.clone(), x.clone() >> 1_u32, x >> Digit::BITS] {
                for radix in 2..=36 {
                    let s = y.to_string_radix(radix);
                    assert_eq!(Arbi::from_str_radix(&s, radix).unwrap(), y);
                    check(&s, radix, false, &y);
                    check(&format!("+00{}", s), radix, false, &y);
                    check(&s.to_uppercase(), radix, false, &y);
                }
                for (radix, prefix) in [(2, "0b"), (8, "0o"), (16, "0x")] {
                    let s = y.to_string_radix(radix);
                    check(&format!("{}{}", prefix, s), radix, true, &y);
                    check(&format!("{}_0_{}_", prefix, s), radix, true, &y);
                }
                let s = y.to_string();
                check(&s, 10, true, &y);
                check(&format!("\"{}\"", s), 0, true, &y);
                if s.len() > 3 {
                    let (head, tail) = s.split_at(3);
                    let continued =
                        format!("\"\\\n +{}\\\n\t  {}\"", head, tail);
                    check(&continued, 0, true, &y);
                }
                let mut separated = String::from("00_");
                for c in s.chars() {
                    separated.push(c);
                    separated.push('_');
                }
                check(&separated, 10, true, &y);
            }
        }
    }

    #[test]
    fn largest_of_each_size_and_the_next_integer() {
        for size in 1..=8 {
            let largest = Arbi::from_slice(&[Digit::MAX; 8][..size], false);
            let next: Arbi = &largest + 1;
            for radix in 2..=36 {
                check(&largest.to_string_radix(radix), radix, false, &largest);
                check(&next.to_string_radix(radix), radix, false, &next);
            }
        }
    }

    #[test]
    #[should_panic(expected = "invalid digit in integer literal")]
    fn suffix() {
        super::capacity("12u8", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit in integer literal")]
    fn hex_suffix() {
        super::capacity("0xffu8", 0, true);
    }

    #[test]
    #[should_panic(expected = "found a float")]
    fn float() {
        super::capacity("1.5", 0, true);
    }

    #[test]
    #[should_panic(expected = "found a float")]
    fn float_ending_with_a_point() {
        super::capacity("1.", 0, true);
    }

    #[test]
    #[should_panic(expected = "the value of the literal is not an integer")]
    fn negative_exponent() {
        super::capacity("1e-1", 0, true);
    }

    #[test]
    #[should_panic(expected = "the value of the literal is not an integer")]
    fn negative_exponent_reaches_a_nonzero_digit() {
        super::capacity("1_001_000e-4", 0, true);
    }

    #[test]
    #[should_panic(expected = "the value of the literal is not an integer")]
    fn exponent_less_than_after_point() {
        super::capacity("1.5e0", 0, true);
    }

    #[test]
    #[should_panic(expected = "the value of the literal is not an integer")]
    fn fraction_only() {
        super::capacity("0.5e0", 0, true);
    }

    #[test]
    #[should_panic(expected = "the value of the literal is not an integer")]
    fn very_negative_exponent() {
        super::capacity("1e-340282366920938463463374607431768211456", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal")]
    fn identifier() {
        super::capacity("_42", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal")]
    fn underscore() {
        super::capacity("_", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal or a string")]
    fn string_literal_with_suffix() {
        super::capacity("\"12\"u8", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal or a string")]
    fn lone_quote() {
        super::capacity("\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "the sign of a string goes inside it")]
    fn negated_string_literal() {
        super::parse::<1>("\"12\"", 0, true, true);
    }

    #[test]
    #[should_panic(expected = "the provided string is empty")]
    fn string_literal_of_a_continuation_only() {
        super::capacity("\"\\\n  \"", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn line_break_in_string_literal() {
        super::capacity("\"12\n34\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn space_in_string_literal() {
        super::capacity("\" 12\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "the exponent is too large")]
    fn exponent_overflow() {
        super::capacity("1e340282366920938463463374607431768211456", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal")]
    fn exponent_without_digits() {
        super::capacity("1e_", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit in integer literal")]
    fn exponent_with_suffix() {
        super::capacity("1e5f64", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit in integer literal")]
    fn exponent_in_hexadecimal_is_a_digit() {
        super::capacity("0x2e7p", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn exponent_in_string() {
        super::capacity("\"1e5\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn prefix_in_string_literal() {
        super::capacity("\"0xff\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn separator_in_string_literal() {
        super::capacity("\"9_001\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "the provided string is empty")]
    fn empty_string_literal() {
        super::capacity("\"\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "the only escape accepted")]
    fn escape_in_string_literal() {
        super::capacity("\"1\\x32\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal")]
    fn raw_string_literal() {
        super::capacity("r\"12\"", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal")]
    fn not_a_literal() {
        super::capacity("x", 0, true);
    }

    #[test]
    #[should_panic(expected = "expected an integer literal")]
    fn prefix_without_digits() {
        super::capacity("0o_", 0, true);
    }

    #[test]
    #[should_panic(expected = "the provided string is empty")]
    fn empty_string() {
        super::capacity("", 10, false);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn sign_only() {
        super::capacity("-", 10, false);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn separator_in_string() {
        super::capacity("9_001", 10, false);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn prefix_in_string() {
        super::capacity("0xff", 16, false);
    }

    #[test]
    #[should_panic(expected = "invalid digit found for the provided radix")]
    fn digit_too_large_for_radix() {
        super::capacity("708", 8, false);
    }

    #[test]
    #[should_panic(expected = "`radix` is not an integer in [2, 36]")]
    fn radix_too_small() {
        super::capacity("0", 1, false);
    }

    #[test]
    #[should_panic(expected = "`radix` is not an integer in [2, 36]")]
    fn radix_too_large() {
        super::capacity("0", 37, false);
    }

    #[test]
    #[should_panic(expected = "must be less than 2^64")]
    fn too_large_for_a_constant() {
        let _ = super::parse::<3>("18446744073709551616", 0, true, false)
            .to_inline();
    }

    #[test]
    fn largest_constant() {
        let max = super::parse::<3>("18446744073709551615", 0, true, true)
            .to_inline();
        assert_eq!(max, -Arbi::from(u64::MAX));
    }

    #[test]
    fn to_string_round_trip() {
        let x = arbi!(-793531459841715586708036168178024323927865769397);
        assert_eq!(
            x.to_string(),
            "-793531459841715586708036168178024323927865769397"
        );
    }
}
