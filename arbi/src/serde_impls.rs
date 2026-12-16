//! [Serde](https://serde.rs) support, enabled by the `serde` feature.

use crate::Arbi;
use alloc::vec::Vec;
use core::fmt;
use serde_core::de::value::SeqAccessDeserializer;
use serde_core::de::{self, Deserialize, Deserializer, SeqAccess, Visitor};
use serde_core::ser::{Serialize, Serializer};

impl Arbi {
    fn to_le_bytes_signed_minimal(&self) -> Vec<u8> {
        let mut bytes = self.to_le_bytes_signed();
        if bytes.is_empty() {
            bytes.push(0);
        }
        bytes
    }
}

/// Requires the `serde` feature.
///
/// - Human-readable formats (JSON, ...): a base-10 string, as produced by
///   [`Display`](core::fmt::Display). For example, `"-1234"`.
/// - Compact formats (Postcard, ...): the shortest two's complement
///   representation in little-endian bytes, as produced by
///   [`Arbi::to_le_bytes_signed()`], except that zero is `[0x00]`.
///
/// Both are independent of the platform.
///
/// # Examples
/// ```
/// use arbi::{Arbi, Pow};
///
/// let a = -Arbi::from(10).pow(30_usize);
///
/// let json = serde_json::to_string(&a).unwrap();
/// assert_eq!(json, r#""-1000000000000000000000000000000""#);
///
/// let b: Arbi = serde_json::from_str(&json).unwrap();
/// assert_eq!(a, b);
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "serde")))]
impl Serialize for Arbi {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        if serializer.is_human_readable() {
            serializer.collect_str(self)
        } else {
            serializer.serialize_bytes(&self.to_le_bytes_signed_minimal())
        }
    }
}

/// Reads the base-10 string form
struct ReadableVisitor;

macro_rules! impl_visit_integer {
    ($($method:ident: $t:ty),* $(,)?) => {
        $(
            fn $method<E>(self, v: $t) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                Ok(Arbi::from(v))
            }
        )*
    };
}

impl<'de> Visitor<'de> for ReadableVisitor {
    type Value = Arbi;

    fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        formatter.write_str("a string containing a base-10 integer")
    }

    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        // Input may be very big, so don't put into error
        v.parse::<Arbi>().map_err(E::custom)
    }

    impl_visit_integer!(
        visit_i64: i64,
        visit_i128: i128,
        visit_u64: u64,
        visit_u128: u128,
    );
}

/// Reads the byte form
struct CompactVisitor;

impl<'de> Visitor<'de> for CompactVisitor {
    type Value = Arbi;

    fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        formatter
            .write_str("a little-endian two's complement integer, as bytes")
    }

    fn visit_bytes<E>(self, v: &[u8]) -> Result<Self::Value, E>
    where
        E: de::Error,
    {
        Ok(Arbi::from_le_bytes_signed(v))
    }

    fn visit_seq<A>(self, seq: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let bytes = Vec::<u8>::deserialize(SeqAccessDeserializer::new(seq))?;
        Ok(Arbi::from_le_bytes_signed(&bytes))
    }
}

/// Requires the `serde` feature.
///
/// - Human-readable formats: any string accepted by
///   [`FromStr`](core::str::FromStr). A bare number such as the JSON `42` is
///   rejected by most formats; use `"42"`.
/// - Compact formats: little-endian two's complement bytes of any length
///   (empty is zero), not necessarily the shortest.
///
/// The size of the integer is not limited.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// let a: Arbi = serde_json::from_str(r#""-123456789""#).unwrap();
/// assert_eq!(a, -123456789);
///
/// assert!(serde_json::from_str::<Arbi>(r#""12a""#).is_err());
/// assert!(serde_json::from_str::<Arbi>("42").is_err());
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "serde")))]
impl<'de> Deserialize<'de> for Arbi {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        if deserializer.is_human_readable() {
            deserializer.deserialize_str(ReadableVisitor)
        } else {
            deserializer.deserialize_bytes(CompactVisitor)
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use crate::{Arbi, DDigit, Digit, SDDigit, SDigit};
    use alloc::string::{String, ToString};
    use alloc::vec;
    use alloc::vec::Vec;
    use serde_test::{
        assert_de_tokens, assert_de_tokens_error, assert_tokens, Configure,
        Token,
    };

    fn leak<T: ?Sized>(boxed: alloc::boxed::Box<T>) -> &'static T {
        alloc::boxed::Box::leak(boxed)
    }

    fn edge_cases() -> Vec<Arbi> {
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
        // Around every power of two (byte or digit boundary)
        for shift in (0..=200_u32).filter(|s| s % 8 <= 1 || s % 8 == 7) {
            let power = Arbi::one() << shift;
            for delta in -2..=2_i32 {
                let value: Arbi = &power + delta;
                values.push(-value.clone());
                values.push(value);
            }
        }
        values
    }

    fn random_cases() -> Vec<Arbi> {
        let (mut rng, _) = get_seedable_rng();
        (0..500)
            .map(|_| {
                let x = random_arbi(rng.gen_range(0..=600));
                if rng.gen() {
                    -x
                } else {
                    x
                }
            })
            .collect()
    }

    /// Reference decoder
    fn decode_reference(bytes: &[u8]) -> Arbi {
        let mut value = Arbi::zero();
        for byte in bytes.iter().rev() {
            value = (value << 8_u32) + *byte;
        }
        if bytes.last().map_or(false, |b| b & 0x80 != 0) {
            value -= Arbi::one() << (8 * bytes.len());
        }
        value
    }

    #[test]
    fn compact_known_values() {
        let cases: &[(i64, &[u8])] = &[
            (0, &[0x00]),
            (0x70, &[0x70]),
            (-0x70, &[0x90]),
            (0x90, &[0x90, 0x00]),
            (-0x90, &[0x70, 0xff]),
            (0x1234, &[0x34, 0x12]),
            (-0x1234, &[0xcc, 0xed]),
            (0xabcd, &[0xcd, 0xab, 0x00]),
            (-0xabcd, &[0x33, 0x54, 0xff]),
            (-0x800000, &[0x00, 0x00, 0x80]),
            (-0x800001, &[0xff, 0xff, 0x7f, 0xff]),
            (0xc0ffee, &[0xee, 0xff, 0xc0, 0x00]),
            (-0xc0ffee, &[0x12, 0x00, 0x3f, 0xff]),
            (i64::MAX, &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]),
            (i64::MIN, &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80]),
        ];
        for (value, bytes) in cases {
            assert_tokens(
                &Arbi::from(*value).compact(),
                &[Token::Bytes(bytes)],
            );
        }

        let mut bytes = [0xff; 17];
        bytes[16] = 0x00;
        assert_tokens(
            &Arbi::from(u128::MAX).compact(),
            &[Token::Bytes(leak(bytes.into()))],
        );
        let mut bytes = [0xff; 17];
        bytes[15] = 0x7f;
        assert_tokens(
            &(Arbi::from(i128::MIN) - Arbi::one()).compact(),
            &[Token::Bytes(leak(bytes.into()))],
        );
    }

    #[test]
    fn compact_is_minimal_and_round_trips() {
        for x in edge_cases().into_iter().chain(random_cases()) {
            let bytes = x.to_le_bytes_signed_minimal();

            // Decodes to same value
            assert_eq!(decode_reference(&bytes), x, "{:?}", bytes);

            assert!(!bytes.is_empty());
            if bytes.len() > 1 {
                assert_ne!(
                    decode_reference(&bytes[..bytes.len() - 1]),
                    x,
                    "{:?}",
                    bytes
                );
            }
            let magnitude_bits = if x.is_negative() {
                // -x - 1
                (-x.clone() - Arbi::one()).size_bits()
            } else {
                x.size_bits()
            };
            assert_eq!(bytes.len() as u128, magnitude_bits / 8 + 1);

            // Round trip through serde
            assert_tokens(&x.compact(), &[Token::Bytes(leak(bytes.into()))]);
        }
    }

    #[test]
    fn compact_agrees_with_primitive_integers() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..2000 {
            let v: i128 = rng.gen::<i128>() >> rng.gen_range(0..128);
            let bytes = Arbi::from(v).to_le_bytes_signed_minimal();
            assert!(bytes.len() <= 16);
            // Sign extend
            let mut buf = if v < 0 { [0xff; 16] } else { [0x00; 16] };
            buf[..bytes.len()].copy_from_slice(&bytes);
            assert_eq!(i128::from_le_bytes(buf), v);
        }
    }

    #[test]
    fn compact_deserializes_every_bytes_flavor() {
        for x in edge_cases() {
            let bytes: &'static [u8] =
                leak(x.to_le_bytes_signed_minimal().into());
            let x = x.compact();
            assert_de_tokens(&x, &[Token::Bytes(bytes)]);
            assert_de_tokens(&x, &[Token::BorrowedBytes(bytes)]);
            assert_de_tokens(&x, &[Token::ByteBuf(bytes)]);

            // Sequence of u8 (w/ or w/out length hint)
            let mut tokens = vec![Token::Seq {
                len: Some(bytes.len()),
            }];
            tokens.extend(bytes.iter().map(|b| Token::U8(*b)));
            tokens.push(Token::SeqEnd);
            assert_de_tokens(&x, &tokens);
            tokens[0] = Token::Seq { len: None };
            assert_de_tokens(&x, &tokens);

            // Tuple of u8
            tokens[0] = Token::Tuple { len: bytes.len() };
            *tokens.last_mut().unwrap() = Token::TupleEnd;
            assert_de_tokens(&x, &tokens);
        }
    }

    #[test]
    fn compact_deserializes_non_minimal_input() {
        // Empty is zero
        assert_de_tokens(&Arbi::zero().compact(), &[Token::Bytes(&[])]);
        assert_de_tokens(
            &Arbi::zero().compact(),
            &[Token::Seq { len: Some(0) }, Token::SeqEnd],
        );

        for x in edge_cases() {
            let minimal = x.to_le_bytes_signed_minimal();
            let sign_byte = if x.is_negative() { 0xff } else { 0x00 };
            for extra in 1..=(2 * core::mem::size_of::<Digit>() + 1) {
                let mut bytes = minimal.clone();
                bytes.resize(minimal.len() + extra, sign_byte);
                assert_eq!(decode_reference(&bytes), x);
                assert_de_tokens(
                    &x.clone().compact(),
                    &[Token::Bytes(leak(bytes.into()))],
                );
            }
        }
    }

    #[test]
    fn compact_deserializes_arbitrary_bytes() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..2000 {
            let len = rng.gen_range(0..=40);
            let bytes: Vec<u8> = (0..len)
                .map(|_| match rng.gen_range(0..4) {
                    0 => 0x00,
                    1 => 0xff,
                    2 => 0x80,
                    _ => rng.gen(),
                })
                .collect();
            let expected = decode_reference(&bytes);
            assert_de_tokens(
                &expected.compact(),
                &[Token::Bytes(leak(bytes.into()))],
            );
        }
    }

    #[test]
    fn compact_ignores_an_untrusted_length_hint() {
        assert_de_tokens(
            &Arbi::from(1).compact(),
            &[
                Token::Seq {
                    len: Some(usize::MAX),
                },
                Token::U8(1),
                Token::SeqEnd,
            ],
        );
    }

    #[test]
    fn compact_rejects_other_types() {
        let expected = "a little-endian two's complement integer, as bytes";
        assert_de_tokens_error::<serde_test::Compact<Arbi>>(
            &[Token::Str("123")],
            &std::format!(
                "invalid type: string \"123\", expected {}",
                expected
            ),
        );
        assert_de_tokens_error::<serde_test::Compact<Arbi>>(
            &[Token::I64(123)],
            &std::format!("invalid type: integer `123`, expected {}", expected),
        );
        assert_de_tokens_error::<serde_test::Compact<Arbi>>(
            &[Token::Seq { len: Some(1) }, Token::U16(256)],
            "invalid value: integer `256`, expected u8",
        );
    }

    #[test]
    fn readable_known_values() {
        for (value, string) in [
            (Arbi::zero(), "0"),
            (Arbi::from(1), "1"),
            (Arbi::from(-1), "-1"),
            (Arbi::from(u64::MAX), "18446744073709551615"),
            (Arbi::from(i64::MIN), "-9223372036854775808"),
            (
                Arbi::from(u128::MAX) + 1,
                "340282366920938463463374607431768211456",
            ),
            (
                Arbi::from(i128::MIN) - 1,
                "-170141183460469231731687303715884105729",
            ),
        ] {
            assert_tokens(&value.readable(), &[Token::Str(string)]);
        }
    }

    #[test]
    fn readable_round_trips() {
        for x in edge_cases().into_iter().chain(random_cases()) {
            let string: &'static str = leak(x.to_string().into_boxed_str());
            let x = x.readable();
            assert_tokens(&x, &[Token::Str(string)]);
            assert_de_tokens(&x, &[Token::BorrowedStr(string)]);
            assert_de_tokens(&x, &[Token::String(string)]);
        }
    }

    #[test]
    fn readable_deserializes_what_from_str_accepts() {
        for (string, expected) in [
            ("+0", 0),
            ("-0", 0),
            ("+123", 123),
            ("000123", 123),
            ("-000123", -123),
        ] {
            assert_de_tokens(
                &Arbi::from(expected).readable(),
                &[Token::Str(string)],
            );
        }
    }

    #[test]
    fn readable_deserializes_native_integers() {
        macro_rules! check {
            ($($token:ident: $t:ty),*) => {
                $(
                    for v in [<$t>::MIN, 0, 1, <$t>::MAX] {
                        assert_de_tokens(
                            &Arbi::from(v).readable(),
                            &[Token::$token(v)],
                        );
                    }
                )*
            };
        }
        check!(I8: i8, I16: i16, I32: i32, I64: i64);
        check!(U8: u8, U16: u16, U32: u32, U64: u64);
    }

    #[test]
    fn readable_rejects_invalid_strings() {
        assert_de_tokens_error::<serde_test::Readable<Arbi>>(
            &[Token::Str("")],
            "The provided string is empty",
        );
        for string in [
            " ", "-", "+", "--1", "1 ", " 1", "1_000", "0x10", "1.0", "1e3",
            "١٢٣",
        ] {
            assert_de_tokens_error::<serde_test::Readable<Arbi>>(
                &[Token::Str(string)],
                "Invalid digit found for the provided base",
            );
        }
    }

    #[test]
    fn readable_rejects_other_types() {
        let expected = "a string containing a base-10 integer";
        assert_de_tokens_error::<serde_test::Readable<Arbi>>(
            &[Token::F64(1.0)],
            &std::format!(
                "invalid type: floating point `1.0`, expected {}",
                expected
            ),
        );
        assert_de_tokens_error::<serde_test::Readable<Arbi>>(
            &[Token::Bool(true)],
            &std::format!(
                "invalid type: boolean `true`, expected {}",
                expected
            ),
        );
        assert_de_tokens_error::<serde_test::Readable<Arbi>>(
            &[Token::Bytes(&[1])],
            &std::format!("invalid type: byte array, expected {}", expected),
        );
        assert_de_tokens_error::<serde_test::Readable<Arbi>>(
            &[Token::Unit],
            &std::format!("invalid type: unit value, expected {}", expected),
        );
    }

    #[test]
    fn json() {
        for x in edge_cases().into_iter().chain(random_cases()) {
            let json = serde_json::to_string(&x).unwrap();
            assert_eq!(json, std::format!("\"{}\"", x));
            assert_eq!(serde_json::from_str::<Arbi>(&json).unwrap(), x);
            assert_eq!(
                serde_json::from_reader::<_, Arbi>(json.as_bytes()).unwrap(),
                x
            );
            let value = serde_json::to_value(&x).unwrap();
            assert_eq!(value, serde_json::Value::String(x.to_string()));
            assert_eq!(serde_json::from_value::<Arbi>(value).unwrap(), x);
        }
    }

    #[test]
    fn json_rejects_everything_but_integer_strings() {
        for json in [
            "0",
            "-1",
            "42",
            "18446744073709551616",
            "1.5",
            "1e3",
            "true",
            "null",
            "[1]",
            "{}",
            "\"1.5\"",
            "\"\"",
        ] {
            assert!(serde_json::from_str::<Arbi>(json).is_err(), "{}", json);
        }
    }

    #[test]
    fn json_inside_containers() {
        let values: Vec<Arbi> =
            vec![Arbi::from(-5), Arbi::zero(), Arbi::from(u128::MAX) * 3];
        let json = serde_json::to_string(&values).unwrap();
        assert_eq!(
            json,
            r#"["-5","0","1020847100762815390390123822295304634365"]"#
        );
        assert_eq!(serde_json::from_str::<Vec<Arbi>>(&json).unwrap(), values);

        let option: Option<Arbi> = serde_json::from_str("null").unwrap();
        assert_eq!(option, None);

        let map: std::collections::BTreeMap<String, Arbi> =
            serde_json::from_str(r#"{"a":"7","b":"-8"}"#).unwrap();
        assert_eq!(map["a"], 7);
        assert_eq!(map["b"], -8);
    }

    #[test]
    fn large() {
        let x: Arbi = Arbi::from(12345) - (Arbi::one() << 100_000_u32);
        let json = serde_json::to_string(&x).unwrap();
        assert_eq!(serde_json::from_str::<Arbi>(&json).unwrap(), x);

        let bytes = x.to_le_bytes_signed_minimal();
        assert_eq!(bytes.len(), 100_000 / 8 + 1);
        assert_tokens(&x.compact(), &[Token::Bytes(leak(bytes.into()))]);
    }
}
