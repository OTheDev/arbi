/*
Copyright 2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use crate::ops::div::impls::{
    s_divrem, s_divrem_basecase, s_divrem_recursive, s_divrem_recursive_short,
    s_divrem_unbalanced,
};
use crate::ops::div::{
    divrem_scratch_size, recursive_scratch_size, recursive_short_scratch_size,
    unbalanced_scratch_size, DIV_RECURSIVE_CUTOFF, DIV_RECURSIVE_CUTOFF_MIN,
};
use crate::ops::mul::MUL_TOOMCOOK3_CUTOFF;
use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution, Rng};
use crate::{Arbi, Digit};
use alloc::vec;
use alloc::vec::Vec;
use rand::rngs::StdRng;

const HIGH_BIT: Digit = 1 << (Digit::BITS - 1);

#[derive(Clone, Copy, Debug)]
enum Pattern {
    Random,
    Zeros,
    Max,
    LowOne,
    Runs,
    NearPowers,
    Sparse,
}

const PATTERNS: [Pattern; 7] = [
    Pattern::Random,
    Pattern::Zeros,
    Pattern::Max,
    Pattern::LowOne,
    Pattern::Runs,
    Pattern::NearPowers,
    Pattern::Sparse,
];

fn digits(pattern: Pattern, len: usize, rng: &mut StdRng) -> Vec<Digit> {
    let die = get_uniform_die(Digit::MIN, Digit::MAX);
    let mut v = vec![0; len];
    match pattern {
        Pattern::Random => v.iter_mut().for_each(|d| *d = die.sample(rng)),
        Pattern::Zeros => {}
        Pattern::Max => v.fill(Digit::MAX),
        Pattern::LowOne => {
            if let Some(d) = v.first_mut() {
                *d = 1;
            }
        }
        Pattern::Runs => {
            let mut i = 0;
            let mut value = if rng.gen() { Digit::MAX } else { 0 };
            while i < len {
                let run = rng.gen_range(1..=core::cmp::max(1, len / 2));
                let end = core::cmp::min(len, i + run);
                v[i..end].fill(value);
                value = !value;
                i = end;
            }
        }
        Pattern::NearPowers => v.iter_mut().for_each(|d| {
            let bit = (1 as Digit) << rng.gen_range(0..Digit::BITS);
            *d = if rng.gen() { bit } else { !bit };
        }),
        Pattern::Sparse => {
            for _ in 0..core::cmp::min(len, 3) {
                let i = rng.gen_range(0..len);
                v[i] = die.sample(rng);
            }
        }
    }
    v
}

fn divisor(
    pattern: Pattern,
    min_top: bool,
    n: usize,
    rng: &mut StdRng,
) -> Vec<Digit> {
    let mut b = digits(pattern, n, rng);
    if min_top {
        b[n - 1] = HIGH_BIT;
    } else {
        b[n - 1] |= HIGH_BIT;
    }
    b
}

fn to_arbi(v: &[Digit]) -> Arbi {
    Arbi::from_digits(v.to_vec(), false)
}

fn dividend(
    kind: usize,
    b: &[Digit],
    m: usize,
    rng: &mut StdRng,
) -> Vec<Digit> {
    let n = b.len();
    let pattern = PATTERNS[rng.gen_range(0..PATTERNS.len())];
    match kind % 6 {
        0 => digits(pattern, n + m, rng),
        1 => {
            let mut a = digits(pattern, n + m, rng);
            a[m..].copy_from_slice(b);
            a
        }
        5 => {
            // Burnikel and Ziegler, Algorithm 2, step (3)(b)
            let mut a = digits(pattern, n + m, rng);
            if 1 <= m && m < n {
                a[n..].copy_from_slice(&b[n - m..]);
                let b2_minus_one: Arbi = to_arbi(&b[..n - m]) - 1;
                if !b2_minus_one.is_negative() && rng.gen() {
                    a[m..n].fill(0);
                    a[m..m + b2_minus_one.vec.len()]
                        .copy_from_slice(&b2_minus_one.vec);
                } else {
                    a[m..n].fill(0);
                }
            }
            a
        }
        2 => {
            let mut a = vec![Digit::MAX; n + m];
            if m == 0 {
                a.copy_from_slice(b);
            } else {
                let b_minus_one: Arbi = to_arbi(b) - 1;
                a[m..].fill(0);
                a[m..m + b_minus_one.vec.len()]
                    .copy_from_slice(&b_minus_one.vec);
            }
            a
        }
        _ => {
            let b_arbi = to_arbi(b);
            let q = to_arbi(&digits(pattern, m, rng));
            let r: Arbi = match rng.gen_range(0..3) {
                0 => Arbi::zero(),
                1 => &b_arbi - 1,
                _ => {
                    let r = to_arbi(&digits(Pattern::Random, n, rng));
                    r % &b_arbi
                }
            };
            let mut a = (q * &b_arbi + r).vec;
            assert!(a.len() <= n + m);
            a.resize(n + m, 0);
            a
        }
    }
}

fn garbage(len: usize, rng: &mut StdRng) -> Vec<Digit> {
    digits(Pattern::Random, len, rng)
}

fn check(a: &[Digit], b: &[Digit], cutoff: usize, rng: &mut StdRng) {
    let n = b.len();
    let m = a.len() - n;
    let context = |what: &str| {
        alloc::format!(
            "{}: cutoff = {}, n = {}, m = {}\na = {:?}\nb = {:?}",
            what,
            cutoff,
            n,
            m,
            a,
            b
        )
    };

    /* Quadratic */
    let mut expected_r = a.to_vec();
    let mut expected_q = garbage(m + 1, rng);
    s_divrem_basecase(&mut expected_q, &mut expected_r, b);
    assert!(expected_r[n..].iter().all(|&d| d == 0), "{}", context("R"));

    {
        let (q, r, b_arbi) =
            (to_arbi(&expected_q), to_arbi(&expected_r[..n]), to_arbi(b));
        assert!(r < b_arbi, "{}", context("R >= B"));
        assert!(expected_q[m] <= 1, "{}", context("q_m > 1"));
        assert_eq!(q * b_arbi + r, to_arbi(a), "{}", context("A != Q B + R"));
    }

    /* Divide and conquer */
    let mut r = a.to_vec();
    let mut q = garbage(m + 1, rng);
    if m <= n {
        let mut scratch = garbage(recursive_scratch_size(n, m, cutoff), rng);
        s_divrem_recursive(&mut q, &mut r, b, cutoff, &mut scratch);
    } else {
        let mut scratch = garbage(unbalanced_scratch_size(n, m, cutoff), rng);
        s_divrem_unbalanced(&mut q, &mut r, b, cutoff, &mut scratch);
    }
    assert_eq!(q, expected_q, "{}", context("Q"));
    assert_eq!(r, expected_r, "{}", context("R"));

    /* Burnikel and Ziegler, Algorithm 2 */
    if cutoff <= m && m < n && expected_q[m] == 0 {
        let mut r = a.to_vec();
        let mut q = garbage(m + 1, rng);
        let mut scratch =
            garbage(recursive_short_scratch_size(n, m, cutoff), rng);
        s_divrem_recursive_short(&mut q, &mut r, b, cutoff, &mut scratch);
        assert_eq!(q, expected_q, "{}", context("short Q"));
        assert_eq!(r, expected_r, "{}", context("short R"));
    }

    /* Dispatcher */
    if cutoff == DIV_RECURSIVE_CUTOFF {
        let mut r = a.to_vec();
        let mut q = garbage(m + 1, rng);
        let mut scratch = garbage(divrem_scratch_size(n, m), rng);
        s_divrem(&mut q, &mut r, b, &mut scratch);
        assert_eq!(q, expected_q, "{}", context("s_divrem Q"));
        assert_eq!(r, expected_r, "{}", context("s_divrem R"));
    }
}

fn check_patterns(
    n: usize,
    m: usize,
    cutoff: usize,
    samples: usize,
    rng: &mut StdRng,
) {
    for _ in 0..samples {
        let pattern = PATTERNS[rng.gen_range(0..PATTERNS.len())];
        let b = divisor(pattern, rng.gen(), n, rng);
        let a = dividend(rng.gen_range(0..6), &b, m, rng);
        check(&a, &b, cutoff, rng);
    }
}

fn check_all_patterns(n: usize, m: usize, cutoff: usize, rng: &mut StdRng) {
    for pattern in PATTERNS {
        for min_top in [false, true] {
            let b = divisor(pattern, min_top, n, rng);
            for kind in 0..6 {
                let a = dividend(kind, &b, m, rng);
                check(&a, &b, cutoff, rng);
            }
        }
    }
}

#[test]
fn small_cutoffs_all_small_sizes() {
    let (mut rng, _) = get_seedable_rng();
    for cutoff in [DIV_RECURSIVE_CUTOFF_MIN, 4, 5, 8] {
        for n in 2..=20 {
            for m in 0..=3 * n + 2 {
                check_patterns(n, m, cutoff, 8, &mut rng);
            }
        }
    }
}

#[test]
fn small_cutoffs_all_patterns() {
    let (mut rng, _) = get_seedable_rng();
    for cutoff in [DIV_RECURSIVE_CUTOFF_MIN, 4, 6] {
        for (n, m) in [
            (2, 2),
            (3, 3),
            (4, 4),
            (5, 5),
            (7, 7),
            (8, 8),
            (16, 16),
            (17, 17),
            (31, 31),
            (9, 4),
            (16, 3),
            (30, 7),
            (33, 32),
            (2, 9),
            (3, 10),
            (8, 16),
            (8, 17),
            (9, 40),
            (16, 80),
        ] {
            check_all_patterns(n, m, cutoff, &mut rng);
        }
    }
}

#[test]
fn sizes_around_cutoff() {
    let (mut rng, _) = get_seedable_rng();
    let t = DIV_RECURSIVE_CUTOFF;
    let sizes = [
        t - 1,
        t,
        t + 1,
        2 * t - 1,
        2 * t,
        2 * t + 1,
        3 * t + 1,
        4 * t - 1,
    ];
    for n in sizes {
        for m in sizes {
            check_patterns(n, m, t, 6, &mut rng);
        }
    }
    for (n, m) in [(2, 5 * t), (t - 1, 3 * t), (3 * t, 0), (3 * t, 1)] {
        check_patterns(n, m, t, 6, &mut rng);
    }
}

#[test]
fn sizes_around_cutoff_all_patterns() {
    let (mut rng, _) = get_seedable_rng();
    let t = DIV_RECURSIVE_CUTOFF;
    for (n, m) in [
        (t, t),
        (t + 1, t),
        (2 * t + 1, 2 * t + 1),
        (3 * t, t + 1),
        (t, 2 * t + 1),
        (t + 1, 5 * t + 3),
    ] {
        check_all_patterns(n, m, t, &mut rng);
    }
}

#[test]
fn large_random() {
    let (mut rng, _) = get_seedable_rng();
    let t = DIV_RECURSIVE_CUTOFF;
    for _ in 0..40 {
        let n = rng.gen_range(2..=12 * t);
        let m = rng.gen_range(0..=12 * t);
        check_patterns(n, m, t, 1, &mut rng);
    }
}

#[test]
fn large_toomcook3_products() {
    let (mut rng, _) = get_seedable_rng();
    let t = DIV_RECURSIVE_CUTOFF;
    let c = MUL_TOOMCOOK3_CUTOFF;
    for (n, m) in [
        (2 * c + 51, 2 * c + 51),
        (3 * c + 7, 2 * c + 30),
        (2 * c + 20, 5 * c + 3),
    ] {
        check_patterns(n, m, t, 2, &mut rng);
    }
}

fn divrem_quadratic(a: &Arbi, b: &Arbi) -> (Arbi, Arbi) {
    assert!(b.size() >= 2);
    let e = b.vec[b.size() - 1].leading_zeros();
    let mut u = (a.abs_ref() << e).vec;
    let v = (b.abs_ref() << e).vec;
    let n = v.len();
    if u.len() < n {
        u.resize(n, 0);
    }
    let mut q = vec![0; u.len() - n + 1];
    s_divrem_basecase(&mut q, &mut u, &v);
    u.truncate(n);
    let q = Arbi::from_digits(q, a.is_negative() != b.is_negative());
    let r = Arbi::from_digits(u, a.is_negative()) >> e;
    (q, r)
}

#[test]
fn divrem_matches_quadratic() {
    let (mut rng, _) = get_seedable_rng();
    let t = DIV_RECURSIVE_CUTOFF;
    let mut sizes: Vec<(usize, usize)> = Vec::new();
    for n in [2, t - 1, t, t + 1, 2 * t, 2 * t + 1, 5 * t] {
        for m in [0, 1, t - 1, t, t + 1, 2 * t + 1, 7 * t] {
            sizes.push((n, m));
        }
    }
    for (n, m) in sizes {
        for _ in 0..4 {
            let pattern = PATTERNS[rng.gen_range(0..PATTERNS.len())];
            let mut b = digits(pattern, n, &mut rng);
            b[n - 1] |= 1 << rng.gen_range(0..Digit::BITS);
            let pattern = PATTERNS[rng.gen_range(0..PATTERNS.len())];
            let a = digits(pattern, n + m, &mut rng);
            let a = Arbi::from_digits(a, rng.gen());
            let b = Arbi::from_digits(b, rng.gen());

            let (q, r) = a.divrem(&b);
            let (expected_q, expected_r) = divrem_quadratic(&a, &b);
            assert_eq!(q, expected_q, "a = {}, b = {}", a, b);
            assert_eq!(r, expected_r, "a = {}, b = {}", a, b);
            assert_eq!(&q * &b + &r, a, "a = {}, b = {}", a, b);
            assert_eq!(&a / &b, expected_q);
            assert_eq!(&a % &b, expected_r);
        }
    }
}

#[test]
fn scratch_sizes() {
    let t = DIV_RECURSIVE_CUTOFF;
    assert_eq!(divrem_scratch_size(t - 1, 100 * t), 0);
    assert_eq!(divrem_scratch_size(100 * t, t - 1), 0);
    assert_eq!(recursive_scratch_size(1000, 2, DIV_RECURSIVE_CUTOFF_MIN), 0);
    for (n, m) in [(t, t), (2 * t, t), (t, 9 * t + 5), (40 * t, 40 * t)] {
        let size = divrem_scratch_size(n, m);
        assert!(size >= core::cmp::min(n, m), "n = {}, m = {}", n, m);
        assert!(size <= 8 * n + 64, "n = {}, m = {}", n, m);
    }
}

/// ```text
/// cargo test --release --features "std,rand" -p arbi ops::div::test::tune_recursive_cutoff -- --ignored --nocapture
/// ```
#[test]
#[ignore]
fn tune_recursive_cutoff() {
    extern crate std;
    use std::time::Instant;
    use std::{print, println};

    let (mut rng, _) = get_seedable_rng();
    let candidates: Vec<usize> = (8..=64).step_by(4).collect();
    let mut sizes: Vec<usize> = (16..=128).step_by(8).collect();
    sizes.extend([160, 200, 256, 320, 400, 512, 800, 1024, 2000]);

    fn time<F: FnMut()>(mut f: F, reps: usize) -> f64 {
        let mut best = f64::INFINITY;
        for _ in 0..7 {
            let start = Instant::now();
            for _ in 0..reps {
                f();
            }
            best = best.min(start.elapsed().as_secs_f64());
        }
        best
    }

    println!("2n by n: time relative to s_divrem_basecase()");
    print!("{:>6}", "n");
    for cutoff in &candidates {
        print!("{:>6}", cutoff);
    }
    println!();
    let mut log_sum = vec![0.0f64; candidates.len()];
    for &n in &sizes {
        let b = divisor(Pattern::Random, false, n, &mut rng);
        let a = digits(Pattern::Random, 2 * n, &mut rng);
        let reps = core::cmp::max(1, 2_000_000 / (n * n));
        let mut q = vec![0; n + 1];
        let mut r = a.clone();
        let quadratic = time(
            || {
                r.copy_from_slice(&a);
                s_divrem_basecase(&mut q, &mut r, &b);
            },
            reps,
        );
        print!("{:>6}", n);
        for (i, &cutoff) in candidates.iter().enumerate() {
            let mut scratch = vec![0; recursive_scratch_size(n, n, cutoff)];
            let ratio = time(
                || {
                    r.copy_from_slice(&a);
                    s_divrem_recursive(
                        &mut q,
                        &mut r,
                        &b,
                        cutoff,
                        &mut scratch,
                    );
                },
                reps,
            ) / quadratic;
            log_sum[i] += ratio.ln();
            print!("{:>6.2}", ratio);
        }
        println!();
    }
    print!("{:>6}", "geo");
    for s in &log_sum {
        print!("{:>6.2}", (s / sizes.len() as f64).exp());
    }
    println!();

    println!("2n by n, cutoff = n: time relative to s_divrem_basecase()");
    for n in (16..=48).step_by(2) {
        let reps = 2_000_000 / (n * n);
        let mut ratios = Vec::new();
        for _ in 0..5 {
            let b = divisor(Pattern::Random, false, n, &mut rng);
            let a = digits(Pattern::Random, 2 * n, &mut rng);
            let mut q = vec![0; n + 1];
            let mut r = a.clone();
            let mut scratch = vec![0; recursive_scratch_size(n, n, n)];
            let quadratic = time(
                || {
                    r.copy_from_slice(&a);
                    s_divrem_basecase(&mut q, &mut r, &b);
                },
                reps,
            );
            let recursive = time(
                || {
                    r.copy_from_slice(&a);
                    s_divrem_recursive(&mut q, &mut r, &b, n, &mut scratch);
                },
                reps,
            );
            ratios.push(recursive / quadratic);
        }
        ratios.sort_by(|x, y| x.partial_cmp(y).unwrap());
        println!("{:>6}{:>7.3} (median of 5)", n, ratios[2]);
    }
}
