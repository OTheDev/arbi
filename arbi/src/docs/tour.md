# Tour

## Memory Reuse

As a general rule, passing an [`Arbi`] by value or by mutable reference tells
the implementation that it may reuse the memory of that integer, for the result
or during the computation, if doing so makes the operation more efficient. The
implementation tries its best to do so. Passing a shared reference keeps the
operand available for later use.

This applies to operators, and to methods, which often come in three forms.
For example:
- [`Arbi::isqrt()`] takes `self` by value and returns the result.
- [`Arbi::isqrt_mut()`] takes `&mut self` and stores the result in `self`.
- [`Arbi::isqrt_ref()`] takes `&self` and returns a new integer.

```rust
use arbi::Arbi;

let a = Arbi::from(u128::MAX);
let b = Arbi::from(u64::MAX);

let c = &a + &b; // a and b can still be used
let d = a + &b; // the memory of a may be reused for the sum
assert_eq!(c, d);
```

## Construct

The following are equivalent and return an [`Arbi`] integer with value `0` (no
memory allocation occurs):

- [`Arbi::new()`]
- [`Arbi::zero()`]

`Arbi::default()` also returns zero, but it is not `const`.

```rust
use arbi::Arbi;

let a = Arbi::new();
let b = Arbi::default();
let c = Arbi::zero();

assert_eq!(a, 0);
assert_eq!(a, b);
assert_eq!(b, c);
```

Construct an [`Arbi`] integer from any primitive integer type value, any [`f64`]
(except for infinities and NaNs), or any string containing a base-`base`
representation of an integer, where `base` must be in [2, 36].

```rust
use arbi::{base::DEC, Arbi};

// From any primitive integer type
let a = Arbi::from(u128::MAX);
assert_eq!(a, u128::MAX);

// From any f64 (except for infinities and NaNs)
let b = Arbi::from(f64::MAX);
assert_eq!(b, f64::MAX);

// From a string
let c = Arbi::from_str_radix("123456789", 10).unwrap();
let d = Arbi::from_str_base("123456789", DEC).unwrap();
assert_eq!(c, 123456789);
assert_eq!(c, d);

use core::str::FromStr;

// Currently, FromStr assumes base 10.
let e = Arbi::from_str("-987654321").unwrap();
assert_eq!(e, -987654321);
let f = "123456789".parse::<Arbi>().unwrap();
assert_eq!(f, 123456789);
```

Use the [`arbi!`](crate::arbi) macro to construct an [`Arbi`] integer from a
literal of any size. The literal is validated and converted at compile time, so
that an invalid literal is a compile error and no parsing occurs when the
program runs.

```rust
use arbi::{arbi, Arbi};

// Integer literals, as in Rust, but of any size
let a = arbi!(340282366920938463463374607431768211456);
let b = arbi!(-0xc0ff_ee00_0000_0000_0000_0000_0000_0000_0000);
let c = arbi!(1e100);
assert_eq!(a, Arbi::from(1) << 128_u32);
assert_eq!(b, -(Arbi::from(0xc0ffee) << 120_u32));
assert_eq!(c.to_string().len(), 101);

// Strings, with an optional radix
let d = arbi!("-zz", 36);
assert_eq!(d, -1295);

// In a const or static item, for magnitudes less than 2^64
const MASK: Arbi = arbi!(const 0xff00_ff00_ff00_ff00);
assert_eq!(MASK, 0xff00ff00ff00ff00_u64);
```

Use [`Arbi::with_capacity_bits()`] or [`Arbi::with_capacity()`] to construct an
integer representing zero with at least a specified capacity:
```rust
use arbi::{Arbi, Assign};

let mut a = Arbi::with_capacity_bits(128);
let initial_capacity = a.capacity_bits();

assert_eq!(a, 0);
assert!(initial_capacity >= 128);

a.assign(u128::MAX);

assert_eq!(a.capacity_bits(), initial_capacity); // no memory allocation needed
assert_eq!(a, u128::MAX);
```

## Assign

[`Assign`] to an [`Arbi`] any primitive integer type value, a floating-point
value, a string, or another [`Arbi`] integer.

The main benefit of assigning is that if there is already enough capacity,
memory allocation need not occur. In contrast, `from` methods typically involve
memory allocation. See also [Memory Reuse](#memory-reuse).

```rust
use arbi::{Arbi, Assign};

let mut a = Arbi::with_capacity(10);
let mut capacity = a.capacity();

// From integer
a.assign(u128::MAX);
assert_eq!(a, u128::MAX);
assert_eq!(a.capacity(), capacity); // no memory allocation occurred

// From float
a.assign(f64::MAX);
assert_eq!(a, f64::MAX);
assert!(a.capacity() > capacity); // memory allocation occured because we needed
                                  // more capacity to represent the value
capacity = a.capacity();

// From string (no need for the Assign trait)
if let Err(e) = a.assign_str_radix("123456789", 10) {
    panic!("Parsing error: {}", e);
}
assert_eq!(a, 123456789);
assert_eq!(a.capacity(), capacity); // no memory allocation occurred

// From another Arbi integer
let b = Arbi::from(987654321);
a.assign(&b);
assert_eq!(a.capacity(), capacity); // no memory allocation occurred
```

## Comparisons

Compare an [`Arbi`] to another [`Arbi`], a primitive integer type value, or a
floating-point value.

All equality and comparison operators are supported `==`, `!=`, `<`, `<=`, `>`,
`>=`.

Comparisons with floating-point values are designed to be consistent with IEEE
754. See [`PartialOrd<f64> for Arbi`](Arbi#impl-PartialOrd<f64>-for-Arbi) for a
description of the semantics of comparing an [`Arbi`] to a floating-point value.

```rust
use arbi::{Arbi, Assign};

let mut a;

// Float
a = Arbi::one();
a <<= 2000_usize;

assert_ne!(a, f64::MAX);
assert!(a < f64::INFINITY);
assert!(a > f64::MAX);

// Integer
a.assign(u64::MAX);
assert_eq!(a, u64::MAX);
assert!(u128::MAX > a);
assert!(a > u32::MAX);

// Arbi
let b = Arbi::one();
assert!(a > b);
assert!(b < a);
```

## To and From a String

In what follows, `base` must be an integer in `[2, 36]`. Moreover, the
`*_radix()` and `*_base()` string-related functions are equivalent, except that
`*_radix()` functions panic on an invalid base and `*_base()` functions cannot
panic due to an invalid base.

Convert any [`Arbi`] integer to a [`String`] containing the base-`base`
representation of the integer.
 - [`Arbi::to_string_radix()`]
 - [`Arbi::to_string_base()`]
 - `Arbi::to_string()` (uses `Arbi::to_string_base()`, assuming base `10`).

Convert any string containing the base-`base` representation of an integer to
an [`Arbi`]
 - [`Arbi::from_str_radix()`]
 - [`Arbi::from_str_base()`]
 - `Arbi::from_str()` (same as `from_str_base()` but assumes base `10` and
   needs [`core::str::FromStr`] in scope).

Assign any string containing the base-`base` representation of an integer to
an [`Arbi`].
 - [`Arbi::assign_str_radix()`]
 - [`Arbi::assign_str_base()`]

```rust
use arbi::{base::OCT, Arbi};
use core::str::FromStr; // needed for from_str() alone

let mut a = Arbi::from(u128::MAX);

// To string
assert_eq!(a.to_string(), u128::MAX.to_string()); // assumes base-10
assert_eq!(a.to_string_radix(16), "ffffffffffffffffffffffffffffffff");
assert_eq!(
    a.to_string_base(OCT),
    "3777777777777777777777777777777777777777777"
);

// From string
assert_eq!(
    Arbi::from_str("340282366920938463463374607431768211455").unwrap(),
    u128::MAX
); // assumes base-10
assert_eq!(
    Arbi::from_str_radix("ffffffffffffffffffffffffffffffff", 16).unwrap(),
    u128::MAX
);
assert_eq!(
    Arbi::from_str_base("3777777777777777777777777777777777777777777", OCT)
        .unwrap(),
    u128::MAX
);

// Assign string
a.assign_str_radix("573c0ff2cce44d2025e04db43", 16);
assert_eq!(a, 0x573c0ff2cce44d2025e04db43_u128);

a.assign_str_base("1772555052337322416757226463207030", OCT);
assert_eq!(a, 0o1772555052337322416757226463207030_u128);
```

## Arithmetic

All standard arithmetic operations are implemented:
- Binary operators: `+`, `-`, `*`, `/`, `%`, `+=`, `-=`, `*=`, `/=`, `%=`
- Unary operators: `-`.

The operands of a binary operator can be [`Arbi`] integers, by value or by
reference, or primitive integers. See [Memory Reuse](#memory-reuse) for which
to choose.

```rust
use arbi::{arbi, Arbi};

let a = arbi!(123456789012345678901234567890);
let b = arbi!(-987654321098765432109876543210);

// By reference, a and b can still be used afterwards
let sum = &a + &b;
let product = &a * &b;
assert_eq!(sum, arbi!(-864197532086419753208641975320));
assert_eq!(
    product,
    arbi!(-121932631137021795226185032733622923332237463801111263526900)
);

// With primitive integers
assert_eq!(&a * 2 - 1, arbi!(246913578024691357802469135779));
assert_eq!(&a % 1000, 890);

// Inplace
let mut c = a.clone();
c += &b;
c *= 2;
assert_eq!(c, sum * 2);
```

Division with `/` and `%` truncates the quotient towards zero, as it does for
primitive integers. Other rounding conventions are also available:
- [`Arbi::divrem()`]: quotient and remainder at once (truncating).
- [`Arbi::div_euclid_ref()`], [`Arbi::rem_euclid_ref()`],
  [`Arbi::divrem_euclid_ref()`]: Euclidean division.
- [`Arbi::divrem_floor_ref()`]: floor division.
- [`Arbi::div_ceil_ref()`]: ceiling division.

```rust
use arbi::Arbi;

let (n, d) = (Arbi::from(-7), Arbi::from(2));

let (q, r) = n.divrem(&d);
assert_eq!((q, r), (Arbi::from(-3), Arbi::from(-1)));

let (q, r) = n.divrem_euclid_ref(&d);
assert_eq!((q, r), (Arbi::from(-4), Arbi::from(1)));
```

The sum or product of the integers of an iterator can be computed with
[`Iterator::sum()`] and [`Iterator::product()`]:

```rust
use arbi::{arbi, Arbi};

// 30!
let factorial: Arbi = (1..=30).map(Arbi::from).product();
assert_eq!(factorial, arbi!(265252859812191058636308480000000));
```

## Bitwise Operations

All standard bitwise operations are implemented. These operators perform bitwise
operations on integers using two's complement representation (with sign
extension).
- Shift operators: `<<`, `>>`, `<<=`, `>>=`.
- Bitwise complement: `!`.
- Bitwise AND, OR, and XOR: `&`, `|`, `^`, `&=`, `|=`, `^=`.

Test, set, clear, or invert (i.e. toggle) a bit at a specified index on the
two's complement representation (with sign extension) of an
[`Arbi`] integer:
- [`Arbi::test_bit()`]
- [`Arbi::set_bit()`]
- [`Arbi::clear_bit()`]
- [`Arbi::invert_bit()`]

Obtain the number of bits needed to represent the absolute value of an [`Arbi`]
integer using [`Arbi::size_bits()`]:

```rust
use arbi::Arbi;
let mut a = Arbi::zero();
assert_eq!(a.size_bits(), 0);
a += 1; // 1
assert_eq!(a.size_bits(), 1);
a += 1; // 10
assert_eq!(a.size_bits(), 2);
a += 1; // 11
assert_eq!(a.size_bits(), 2);
```

## To Built-In Integer

In what follows, let `*` denote any primitive integer type name:
`i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize`.

Methods
- `wrapping_to_*()`: convert this [`Arbi`] integer to a primitive integer type value.
  This is “wrapping”.
  
  See [`Arbi::wrapping_to_i32()`].

- `checked_to_*()`: try to convert this [`Arbi`] integer to a primitive integer
  type value. If this [`Arbi`] integer does not fit in the target primitive
  integer type, returns `None`. 
  
  See [`Arbi::checked_to_i32()`].

- `fits_*()`: test if this [`Arbi`] integer fits in a primitive integer type.
  The [`Fits`] trait can also be used to do the same thing.
  
  See [`Arbi::fits_i32()`] and also the [`Fits`] trait.

## To Float

Convert an [`Arbi`] integer to a floating-point value using the
[`Arbi::to_f64()`] and [`Arbi::to_f32()`] methods.

```rust
use arbi::{Arbi, Pow};

let a = Arbi::from(-987654321);
assert_eq!(a.to_f64(), -987654321.0);
assert_eq!(a.to_f32(), -987654321_i32 as f32);

let b = Arbi::from(1_u64 << 32);
assert_ne!((&b).pow(31_usize).to_f64(), f64::INFINITY);
assert_eq!((&b).pow(32_usize).to_f64(), f64::INFINITY);
assert_eq!((&b).pow(4_usize).to_f32(), f32::INFINITY);
```

## Exponentiation

Raise an [`Arbi`] integer to the power of a [`usize`], [`u128`], or another
[`Arbi`] integer using the [`Pow`] trait.

```rust
use arbi::{Arbi, Pow};

let mut a = Arbi::from(2);
a = a.pow(128_usize);
assert_eq!(
    a,
    Arbi::from_str_radix("100000000000000000000000000000000", 16).unwrap()
);
```

## Roots, Logarithms and GCD

- [`Arbi::isqrt()`]: integer square root.
- [`Arbi::ilog2()`], [`Arbi::ilog10()`], [`Arbi::ilog()`]: integer logarithms.
- [`Arbi::gcd_ref()`]: greatest common divisor.

```rust
use arbi::{arbi, Arbi};

let a = arbi!(1e100);

assert_eq!(a.isqrt_ref(), arbi!(1e50));
assert_eq!(a.ilog10_ref(), 100);
assert_eq!(a.ilog2(), 332);
assert_eq!(a.gcd_ref(&arbi!(6e50)), arbi!(2e50));
```

## Modular Arithmetic

Add, subtract, negate, multiply, divide, invert or exponentiate modulo an
[`Arbi`] integer:
- [`Arbi::addmod_ref()`], [`Arbi::submod_ref()`], [`Arbi::negmod_ref()`]
- [`Arbi::mulmod_ref()`], [`Arbi::divmod_ref()`], [`Arbi::invert_ref()`]
- [`Arbi::powmod_ref()`]

```rust
use arbi::{arbi, Arbi};

// 2^255 - 19, a prime
let p = arbi!(
    57896044618658097711785492504343953926634992332820282019728792003956564819949
);
let a = Arbi::from(u128::MAX);

// p is prime and does not divide a, so a^(p - 1) mod p is 1
assert_eq!(a.powmod_ref(&(&p - 1), &p), 1);

let inverse = a.invert_ref(&p).unwrap();
assert_eq!(a.mulmod_ref(&inverse, &p), 1);
```

If many operations are needed with the same modulus, prepare a [`Modulus`] once
and compute with its [`Residue`]s. The preparation for the modulus is then done
once, rather than in every operation.

```rust
use arbi::{arbi, Arbi, Modulus};

let p = arbi!(
    57896044618658097711785492504343953926634992332820282019728792003956564819949
);
let m = Modulus::new(&p);

let x = m.residue(&Arbi::from(u128::MAX));
let y = m.residue(&Arbi::from(-5));

// (x + y) * x^(-1) = 1 + y * x^(-1)
let lhs = (&x + &y) * x.invert().unwrap();
let rhs = m.one() + y.div(&x).unwrap();
assert_eq!(lhs, rhs);

// Back to an integer in [0, p)
assert!(lhs.to_arbi() < p);
```

## Random Integers

Enable one of the `rand_0_8`, `rand_0_9` or `rand_0_10` features, for that
version of [rand](https://docs.rs/rand/latest/rand/), to generate random
integers. Each has a module of the same name with a `RandomArbi` trait, which
adds methods to the random number generators of rand.

```rust
# #[cfg(feature = "rand_0_9")]
# extern crate rand09 as rand;
# #[cfg(feature = "rand_0_9")]
use arbi::rand_0_9::RandomArbi;
# #[allow(unused_imports)]
use arbi::{arbi, Arbi};
# #[cfg(feature = "rand_0_9")]
use rand::Rng;

# #[cfg(feature = "rand_0_9")]
fn examples<R: Rng>(rng: &mut R) {
    // At most 256 bits, or exactly 256 bits
    let a = rng.random_arbi_bits(256);
    assert!(a >= 0 && a.size_bits() <= 256);
    let a = rng.random_arbi_exact_bits(256);
    assert_eq!(a.size_bits(), 256);

    // In [0, 10^30) or [-10^30, 10^30)
    let upper = arbi!(1e30);
    let lower = -&upper;
    let a = rng.random_arbi_below(&upper);
    assert!(a >= 0 && a < upper);
    let a = rng.random_arbi_range(&lower, &upper);
    assert!(lower <= a && a < upper);

    // With the ranges of rand
    let a = rng.random_range(lower.clone()..upper.clone());
    assert!(lower <= a && a < upper);
}
# fn main() {}
```

## Serde

With the `serde` feature, [`Arbi`] integers can be serialized and deserialized
with [serde](https://docs.rs/serde/latest/serde/). Human-readable formats, such
as JSON, use a base-10 string. Compact formats use the two's complement
representation in little-endian bytes. Both are independent of the platform.

```rust
# #[cfg(feature = "serde")]
# {
use arbi::{arbi, Arbi};

let a = arbi!(-1e30);

let json = serde_json::to_string(&a).unwrap();
assert_eq!(json, r#""-1000000000000000000000000000000""#);

let b: Arbi = serde_json::from_str(&json).unwrap();
assert_eq!(a, b);
# }
```

## Generic Code

Enable the `num-traits` feature to use [`Arbi`] integers with generic code
written against the traits of
[num-traits](https://docs.rs/num-traits/latest/num_traits/), such as `Zero`,
`One`, `Num`, `Signed`, `Pow`, and `Euclid`. Traits that assume a fixed width,
such as `Bounded` and `PrimInt`, are not implemented.

```rust
# #[cfg(feature = "num-traits")]
# {
use arbi::{arbi, Arbi};
use num_traits::Num;

fn sum_of_squares<T: Num + Clone>(values: &[T]) -> T {
    values
        .iter()
        .fold(T::zero(), |acc, x| acc + x.clone() * x.clone())
}

// Works for primitive integers and for Arbi integers
assert_eq!(sum_of_squares(&[3_u32, 4]), 25);
assert_eq!(
    sum_of_squares(&[arbi!(1e20), arbi!(-3)]),
    arbi!(10000000000000000000000000000000000000009)
);
# }
```

## To and From Bytes

Convert an [`Arbi`] integer to and from its two's complement representation as
bytes, or the bytes of its absolute value, in little-endian, big-endian or
native byte order. See, for example:
- [`Arbi::to_be_bytes()`], [`Arbi::from_be_bytes()`]
- [`Arbi::to_be_bytes_magnitude()`], [`Arbi::from_be_bytes_magnitude()`]

```rust
use arbi::Arbi;

let a = Arbi::from(0x0102030405060708090a_u128);
let bytes = a.to_be_bytes_magnitude();

assert_eq!(bytes, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
assert_eq!(Arbi::from_be_bytes_magnitude(&bytes), a);
```

## Display/Formatting

`core::fmt`'s [`Display`](Arbi#impl-Display-for-Arbi) trait is implemented for
`Arbi` integers, which uses its base-10 representation and by extension, so does
`Arbi::to_string()`.

```rust
use arbi::Arbi;
let a = Arbi::from(-12345);
assert_eq!(format!("{a}"), "-12345");
assert_eq!(a.to_string(), "-12345");
```

`core::fmt`'s [`LowerHex`](Arbi#impl-LowerHex-for-Arbi), [`UpperHex`](Arbi#impl-UpperHex-for-Arbi),
[`Octal`](Arbi#impl-Octal-for-Arbi), and [`Binary`](Arbi#impl-Binary-for-Arbi)
traits are also implemented. Thus, `x`, `X`, `o`, and `b` formatting are
supported, with an optional `#` flag for `0x`, `0o`, or `0b` prefixes.

In these cases, the formatted output of an `Arbi`
integer consists of a `-` prefix for negative values, followed optionally by
`0x`, `0o`, or `0b` prefixes when the `#` flag is used, and then the magnitude
in the specified base.

For example:

```rust
use arbi::Arbi;
let a = Arbi::from(-0xC0FFEE);
assert_eq!(format!("{a:x}"), "-c0ffee");
assert_eq!(format!("{a:#x}"), "-0xc0ffee");
```

[`LowerExp`](Arbi#impl-LowerExp-for-Arbi) and
[`UpperExp`](Arbi#impl-UpperExp-for-Arbi) are implemented too, for scientific
notation with `e` and `E`:

```rust
use arbi::Arbi;
let a = Arbi::from(1234500);
assert_eq!(format!("{a:e}"), "1.2345e6");
assert_eq!(format!("{a:.2e}"), "1.23e6");
```
