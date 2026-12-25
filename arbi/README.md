[![Test](https://github.com/OTheDev/arbi/actions/workflows/test.yml/badge.svg?branch=main)](https://github.com/OTheDev/arbi/actions/workflows/test.yml?query=branch%3Amain)
[![Static Analysis](https://github.com/OTheDev/arbi/actions/workflows/static.yml/badge.svg?branch=main)](https://github.com/OTheDev/arbi/actions/workflows/static.yml?query=branch%3Amain)
[![github](https://img.shields.io/badge/GitHub-OTheDev/arbi-4467C4?logo=github&labelColor=24292e)](https://github.com/OTheDev/arbi)
[![docs.rs](https://img.shields.io/docsrs/arbi?color=4467C4&labelColor=24292e&label=Docs)](https://docs.rs/arbi/latest/arbi/)
![Crates.io License](https://img.shields.io/crates/l/arbi?color=4467C4&labelColor=24292e&label=License)
![MSRV](https://img.shields.io/badge/MSRV-1.65-4467C4?logo=rust&labelColor=24292e)
[![crates.io](https://img.shields.io/crates/d/arbi?color=4467C4&labelColor=24292e&label=Downloads)](https://crates.io/crates/arbi)

# arbi

`arbi` implements an arbitrary precision integer (bigint) type: [`Arbi`](https://docs.rs/arbi/latest/arbi/struct.Arbi.html).

It aims to be the most efficient permissively licensed big integer library for
Rust. It is written entirely in safe Rust, is `no_std`, and has no dependencies
by default.

## Usage

Add `arbi` to your project:

```sh
cargo add arbi
```

An `Arbi` integer is intended to behave like a primitive integer type where it
makes sense, except that it cannot overflow:

```rust
use arbi::{arbi, Arbi, Pow};

// From a literal of any size (converted at compile time), from any primitive
// integer, or from a string
let p = arbi!(
    57896044618658097711785492504343953926634992332820282019728792003956564819949
);
let a = Arbi::from(u128::MAX);
let b: Arbi = "-123456789012345678901234567890".parse().unwrap();

// Operators take integers by value or by reference, and primitive integers
assert_eq!(p, Arbi::from(2).pow(255_usize) - 19);
assert_eq!(&a + 1, Arbi::from(1) << 128_u32);
assert!(&a * &b < i128::MIN);

// 30!
let factorial: Arbi = (1..=30).map(Arbi::from).product();
assert_eq!(factorial, arbi!(265252859812191058636308480000000));

// Number theory and modular arithmetic. p is prime
assert_eq!(factorial.gcd_ref(&a), 255);
assert_eq!(a.powmod_ref(&(&p - 1), &p), 1);
let inverse = a.invert_ref(&p).unwrap();
assert_eq!(a.mulmod_ref(&inverse, &p), 1);

// Formatting
assert_eq!(format!("{a:#x}"), "0xffffffffffffffffffffffffffffffff");
assert_eq!(format!("{factorial:e}"), "2.6525285981219105863630848e32");
```

See the [tour](https://docs.rs/arbi/latest/arbi/docs/tour/index.html) for more
of what the library offers.

## Features

- **Efficient**.

  Small integers (at most `u128::MAX` in absolute value, if a digit has 64 bits)
  are stored inline, avoiding dynamic memory allocation.

  Large integers use asymptotically fast algorithms. For example, Karatsuba,
  Toom-Cook 3 and Schönhage-Strassen multiplication, divide-and-conquer and
  Barrett division, divide-and-conquer conversion to and from strings,
  Lehmer's GCD algorithm, and Montgomery modular exponentiation.

- **No dependencies** by default. See [Optional features](#optional-features).

- **`no_std`**.

  This crate is `no_std` and utilizes the [`alloc`](https://doc.rust-lang.org/1.82.0/alloc/index.html) crate for dynamic memory allocation.

- **`forbid(unsafe_code)`**.

  Statically guarantees that crate code does not use `unsafe` Rust.

- **Pure Rust** implementation.

## Optional features

None are enabled by default.

| Feature      | Enable it if you need to                                                                                     | Depends on                                                  |
| ------------ | ------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------- |
| `std`        | use the `std::error::Error` implementations for error types (it is not used for other purposes)              |                                                             |
| `rand_*`     | generate random integers. Specify `rand_0_8`, `rand_0_9` or `rand_0_10` for that version of rand (`rand_0_10` requires Rust 1.85, above arbi's MSRV of 1.65) | [rand](https://docs.rs/rand/latest/rand/)                   |
| `serde`      | serialize and deserialize integers                                                                           | [serde](https://docs.rs/serde/latest/serde/)                |
| `num-traits` | use integers with generic code written against the `num-traits` traits                                       | [num-traits](https://docs.rs/num-traits/latest/num_traits/) |
| `zeroize`    | overwrite integers with zeros, for example so that secrets do not stay in memory. Operations on `Arbi` integers are, in general, not constant-time. A constant-time API for modular arithmetic is in the works.                             | [zeroize](https://docs.rs/zeroize/latest/zeroize/)          |

## License

This project is dual-licensed under either the [Apache License, Version 2.0](https://github.com/OTheDev/arbi/blob/main/LICENSE-APACHE)
or the [MIT License](https://github.com/OTheDev/arbi/blob/main/LICENSE-MIT),
at your option.

## Contributing

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this project by you shall be dual-licensed as above, without
any additional terms or conditions.
