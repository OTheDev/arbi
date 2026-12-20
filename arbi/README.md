[![Test](https://github.com/OTheDev/arbi/actions/workflows/test.yml/badge.svg?branch=main)](https://github.com/OTheDev/arbi/actions/workflows/test.yml?query=branch%3Amain)
[![Static Analysis](https://github.com/OTheDev/arbi/actions/workflows/static.yml/badge.svg?branch=main)](https://github.com/OTheDev/arbi/actions/workflows/static.yml?query=branch%3Amain)
[![github](https://img.shields.io/badge/GitHub-OTheDev/arbi-4467C4?logo=github&labelColor=24292e)](https://github.com/OTheDev/arbi)
[![docs.rs](https://img.shields.io/docsrs/arbi?color=4467C4&labelColor=24292e&label=Docs)](https://docs.rs/arbi/latest/arbi/)
![Crates.io License](https://img.shields.io/crates/l/arbi?color=4467C4&labelColor=24292e&label=License)
![MSRV](https://img.shields.io/badge/MSRV-1.65-4467C4?logo=rust&labelColor=24292e)
[![crates.io](https://img.shields.io/crates/d/arbi?color=4467C4&labelColor=24292e&label=Downloads)](https://crates.io/crates/arbi)

# arbi

`arbi` implements an Arbitrary Precision Integer type: [`Arbi`](https://docs.rs/arbi/latest/arbi/struct.Arbi.html).

## Features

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
