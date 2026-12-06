/*
Copyright 2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

/*
FFT Multiplication (Schonhage-Strassen Algorithm)
--------------------------------------------------------------------------------
This file is based on Brent and Zimmermann Section 2.3 (The Fourier Transform),
Modern Computer Arithmetic. Of particular interest are
    Algorithm 2.2 ForwardFFT
    Algorithm 2.3 BackwardFFT
    Algorithm 2.4 FFTMulMod (Schonhage-Strassen Algorithm, O(n log n log log n),
    multiplying two n-bit integers)

Notation from the book:
    A, B        0 <= A, B < 2^n + 1
    C           C = A B mod (2^n + 1)
    K, k        K = 2^k
    M           n = M K. A, B are decomposed into K blocks of M bits
    n'          blocks multiplied modulo 2^n' + 1
    θ           θ = 2^{n'/K}
    ω           ω = θ^2, principal K-th root of unity
    a, b, c     vectors, K residues modulo 2^n' + 1

In Brent and Zimmermann, n, M, n' are in bits. Below, we treat each as multiples
of Digit::BITS so that variables n, M, ndash are in Digits. Since θ, ω are
powers of 2, variables log_theta and log_omega represent their exponents (below,
lg and log always denote binary logarithm unless stated otherwise).

    Residues modulo 2^n' + 1 are stored in ndash + 1 digits; in [0, 2^n'].
    Modulo 2^n' + 1, we have 2^n' = -1.

Vector a = [a0, a1, ..., a_{K - 1}] with a_j representing digits
[j len, (j + 1) len), where len = ndash + 1.

Below we define (own notation):
    β = 2^Digit::BITS
*/

#![allow(non_snake_case)]

use super::impls::s_mul_aligned;
use super::square::s_square;
use super::{
    aligned_scratch_size, square_scratch_size, MUL_FFT_CUTOFF,
    MUL_KARATSUBA_CUTOFF, MUL_SQUARE_FFT_CUTOFF, MUL_TOOMCOOK3_CUTOFF,
};
use crate::comparisons::s_cmp;
use crate::ops::add::impls::{
    s_iadd, s_iadd_aligned, s_iadd_digit, s_isub, s_isub_aligned, s_isub_digit,
    s_sub_aligned,
};
use crate::ops::shl::impls::s_shl;
use crate::Digit;
use core::cmp::Ordering;

const BITS: usize = Digit::BITS as usize;

/// a <- a mod (2^n' + 1), MSD of a arbitrary.
///
/// Write a = L + msd 2^n', where msd is the MSD and 0 <= L < 2^n'. Modulo
/// 2^n' + 1, 2^n' = -1 ==> a = L - msd. If L >= msd, L - msd is in [0, 2^n')
/// in [0, 2^n']. If L < msd, L - msd is negative and because msd is one digit,
/// adding the modulus ==> L - msd + 2^n' + 1 in [1, 2^n'] in [0, 2^n'].
pub(crate) fn s_canonical_mod(a: &mut [Digit]) {
    let ndash = a.len() - 1;
    let msd = a[ndash];
    if msd == 0 {
        return;
    }
    a[ndash] = 0;
    if s_isub_digit(&mut a[..ndash], msd) {
        // Borrow ==> + 2^n'. Add remaining 1 of modulus.
        s_iadd_digit(a, 1);
    }
}

/// a <- (a + b) mod (2^n' + 1)
pub(crate) fn s_iadd_mod(a: &mut [Digit], b: &[Digit]) {
    s_iadd_aligned(a, b);
    s_canonical_mod(a);
}

/// r <- (a - b) mod (2^n' + 1)
pub(crate) fn s_sub_mod(r: &mut [Digit], a: &[Digit], b: &[Digit]) {
    let ndash = a.len() - 1;
    if s_sub_aligned(r, a, b) {
        s_iadd_digit(r, 1);
        r[ndash] = r[ndash].wrapping_add(1);
    }
}

/// a <- -a mod (2^n' + 1)
pub(crate) fn s_negate_mod(a: &mut [Digit]) {
    let ndash = a.len() - 1;
    // 0 - a (two's complement)
    for d in a.iter_mut() {
        *d = !*d;
    }
    let zero = s_iadd_digit(a, 1);
    if !zero {
        s_iadd_digit(a, 1);
        a[ndash] = a[ndash].wrapping_add(1);
    }
}

/// r <- 2^exp a mod (2^n' + 1), 0 <= exp < n', num_digits(a) <= ndash (a does
/// not have to be reduced), num_digits(tmp) >= num_digits(a) + 1
pub(crate) fn s_set_shl_mod(
    r: &mut [Digit],
    a: &[Digit],
    exp: usize,
    tmp: &mut [Digit],
) {
    let ndash = r.len() - 1;
    let alen = a.len();

    debug_assert!(alen <= ndash);
    debug_assert!(exp < ndash * BITS);

    r.fill(0);
    if alen == 0 {
        return;
    }
    let dig_shift = exp / BITS;
    let bit_shift = (exp % BITS) as u32;

    // shifted = 2^bit_shift a, alen + 1 digits
    let shifted = &mut tmp[..alen + 1];
    if bit_shift == 0 {
        shifted[..alen].copy_from_slice(a);
        shifted[alen] = 0;
    } else {
        shifted[alen] = s_shl(&mut shifted[..alen], a, bit_shift);
    }

    // With β = 2^Digit::BITS:
    // 2^exp a = β^dig_shift shifted
    //         = β^dig_shift lo + 2^n' hi
    //         = β^dig_shift lo - hi,
    // where lo = shifted[0:ndash - dig_shift], hi is the high part of shifted
    let split = core::cmp::min(alen + 1, ndash - dig_shift);
    r[dig_shift..dig_shift + split].copy_from_slice(&shifted[..split]);
    if split < alen + 1 && s_isub(r, &shifted[split..]) {
        // r <- r + (2^n' + 1) (with wrapping)
        s_iadd_digit(r, 1);
        r[ndash] = r[ndash].wrapping_add(1);
    }
}

/// r <- 2^exp a mod (2^n' + 1), 0 <= exp < 2 n', num_digits(tmp) = ndash
pub(crate) fn s_shl_mod(
    r: &mut [Digit],
    a: &[Digit],
    exp: usize,
    tmp: &mut [Digit],
) {
    let ndash = a.len() - 1;

    debug_assert!(exp < 2 * ndash * BITS);

    // 2^n' = -1 ==> 2^exp = -2^{exp - n'} for exp >= n'
    let (minus, exp) = if exp >= ndash * BITS {
        (true, exp - ndash * BITS)
    } else {
        (false, exp)
    };
    let dig_shift = exp / BITS;
    let bit_shift = (exp % BITS) as u32;

    if a[ndash] != 0 {
        // a = 2^n' = -1 ==> 2^exp a = -2^exp
        r.fill(0);
        r[dig_shift] = 1 << bit_shift;
        if !minus {
            s_negate_mod(r);
        }
        return;
    }

    // Write a = a_lo + β^{ndash - dig_shift} a_hi, a_hi of dig_shift digits.
    // 2^exp a = β^dig_shift 2^bit_shift a_lo + 2^n' 2^bit_shift a_hi
    //         = β^dig_shift 2^bit_shift a_lo - 2^bit_shift a_hi
    //
    // The digit shifted out the top of β^dig_shift 2^bit_shift a_lo, i.e. c,
    // is at 2^n'. It is subtracted too.
    let (a_lo, a_hi) = a[..ndash].split_at(ndash - dig_shift);
    r[..dig_shift].fill(0);
    r[ndash] = 0;
    let c = if bit_shift == 0 {
        r[dig_shift..ndash].copy_from_slice(a_lo);
        0
    } else {
        s_shl(&mut r[dig_shift..ndash], a_lo, bit_shift)
    };
    let mut borrow = false;
    if dig_shift > 0 {
        // hi = 2^bit_shift a_hi, dig_shift + 1 digits
        let hi = &mut tmp[..dig_shift + 1];
        if bit_shift == 0 {
            hi[..dig_shift].copy_from_slice(a_hi);
            hi[dig_shift] = 0;
        } else {
            hi[dig_shift] = s_shl(&mut hi[..dig_shift], a_hi, bit_shift);
        }
        borrow = s_isub(r, hi);
    }
    // At most one borrow occurs from the two subtractions. Before the
    // subtractions, hi + c < 2^n' and r >= 0, which implies r - hi - c > -2^n'.
    // If two borrows would occur then r - hi - c < -β^{ndash + 1}, which would
    // contradict the above bound.
    borrow |= s_isub_digit(r, c);
    if borrow {
        // r <- r + (2^n' + 1) (with wrapping)
        s_iadd_digit(r, 1);
        r[ndash] = r[ndash].wrapping_add(1);
    }

    if minus {
        s_negate_mod(r);
    }
}

/// a <- product2 mod (2^n' + 1)
/// product2 the product of two residues. num_digits(product2) = 2 ndash + 2;
/// product2 <= 2^{2n'}.
pub(crate) fn s_reduce_mod(a: &mut [Digit], product2: &[Digit]) {
    let ndash = a.len() - 1;
    let (lo, hi) = product2.split_at(ndash);
    let (mid, hi) = hi.split_at(ndash);
    debug_assert!(hi[0] <= 1 && hi[1] == 0);
    // product2 = lo + 2^n' mid + 2^{2n'} hi = lo - mid + hi
    a[..ndash].copy_from_slice(lo);
    a[ndash] = 0;
    if s_isub_aligned(&mut a[..ndash], mid) {
        // a[0:ndash] has the difference, 2^n' = (2^n' + 1) - 1
        s_iadd_digit(a, 1);
    }
    s_iadd_digit(a, hi[0]);
}

/// a <- a b mod (2^n' + 1)
/// num_digits(product2) = 2 ndash + 2
pub(crate) fn s_imul_mod(
    a: &mut [Digit],
    b: &[Digit],
    product2: &mut [Digit],
    scratch: &mut [Digit],
) {
    s_mul_aligned(product2, a, b, scratch);
    s_reduce_mod(a, product2);
}

/// a <- a^2 mod (2^n' + 1)
/// num_digits(product2) = 2 ndash + 2
pub(crate) fn s_isquare_mod(
    a: &mut [Digit],
    product2: &mut [Digit],
    scratch: &mut [Digit],
) {
    s_square(product2, a, scratch);
    s_reduce_mod(a, product2);
}

/// bitrev(j, K): "returns the bit-reversal of the integer j, considered as an
/// integer of lg K bits" (p. 57, Brent and Zimmermann).
pub(crate) fn bitrev(j: usize, K: usize) -> usize {
    debug_assert!(K.is_power_of_two() && j < K);
    if K == 1 {
        0
    } else {
        j.reverse_bits() >> (usize::BITS - K.trailing_zeros())
    }
}

/// "Butterfly operation" (see p. 57, Brent and Zimmermann).
/// [ai, aj] <- [ai + 2^exp aj, ai - 2^exp aj], i < j, 0 <= exp < 2 n'
///
/// num_digits(tmp) = 2 ndash + 1
fn s_butterfly(
    a: &mut [Digit],
    len: usize,
    i: usize,
    j: usize,
    exp: usize,
    tmp: &mut [Digit],
) {
    debug_assert!(i < j);
    let (lo, hi) = a.split_at_mut(j * len);
    let ai = &mut lo[i * len..(i + 1) * len];
    let aj = &mut hi[..len];
    let (shifted, tmp) = tmp.split_at_mut(len);
    if exp == 0 {
        shifted.copy_from_slice(aj);
    } else {
        s_shl_mod(shifted, aj, exp, tmp);
    }
    s_sub_mod(aj, ai, shifted);
    s_iadd_mod(ai, shifted);
}

/// Algorithm 2.2 ForwardFFT
/// In: vector a = [a0, a1, ..., a_{K - 1}], ω principal K-th root of unity,
/// K = 2^k
/// Out: in-place transformed vector ahat, bit-reversed
///
/// num_digits(tmp) = 2 ndash + 1
///
/// Below, aj is the element (start + j stride).
pub(crate) fn s_forward_fft(
    a: &mut [Digit],
    len: usize,
    start: usize,
    stride: usize,
    K: usize,
    log_omega: usize,
    tmp: &mut [Digit],
) {
    let at = |j: usize| start + j * stride;
    // (1) if K = 2 then
    if K == 2 {
        // (2) [a0, a1] <- [a0 + a1, a0 - a1]
        s_butterfly(a, len, at(0), at(1), 0, tmp);
    // (3) else
    } else {
        // (4) [a0, a2, ..., a_{K-2}] <- ForwardFFT([a0, a2, ..., a_{K-2}], ω^2, K/2)
        s_forward_fft(a, len, at(0), 2 * stride, K / 2, 2 * log_omega, tmp);
        // (5) [a1, a3, ..., a_{K-1}] <- ForwardFFT([a1, a3, ..., a_{K-1}], ω^2, K/2)
        s_forward_fft(a, len, at(1), 2 * stride, K / 2, 2 * log_omega, tmp);
        // (6) for j from 0 to K/2 - 1 do
        for j in 0..K / 2 {
            // (7) [a_{2j}, a_{2j+1}] <-
            //     [a_{2j} + ω^bitrev(j,K/2) a_{2j+1}, a_{2j} - ω^bitrev(j,K/2) a_{2j+1}]
            let exp = log_omega * bitrev(j, K / 2);
            s_butterfly(a, len, at(2 * j), at(2 * j + 1), exp, tmp);
        }
    }
}

/// Algorithm 2.3 BackwardFFT
/// In: vector a bit-reversed, ω principal K-th root of unity, K = 2^k
/// Out: in-place transformed vector atilde, normal order
///
/// num_digits(tmp) = 2 ndash + 1
///
/// Below, aj is the element (start + j stride).
pub(crate) fn s_backward_fft(
    a: &mut [Digit],
    len: usize,
    start: usize,
    stride: usize,
    K: usize,
    log_omega: usize,
    tmp: &mut [Digit],
) {
    let at = |j: usize| start + j * stride;
    // (1) if K = 2 then
    if K == 2 {
        // (2) [a0, a1] <- [a0 + a1, a0 - a1]
        s_butterfly(a, len, at(0), at(1), 0, tmp);
    // (3) else
    } else {
        // (4) [a0, ..., a_{K/2-1}] <- BackwardFFT([a0, ..., a_{K/2-1}], ω^2, K/2)
        s_backward_fft(a, len, at(0), stride, K / 2, 2 * log_omega, tmp);
        // (5) [a_{K/2}, ..., a_{K-1}] <- BackwardFFT([a_{K/2}, ..., a_{K-1}], ω^2, K/2)
        s_backward_fft(a, len, at(K / 2), stride, K / 2, 2 * log_omega, tmp);
        // (6) for j from 0 to K/2 - 1 do [note that ω^{-j} = ω^{K-j}]
        for j in 0..K / 2 {
            // (7) [aj, a_{K/2+j}] <- [aj + ω^{-j} a_{K/2+j}, aj - ω^{-j} a_{K/2+j}]
            let exp = log_omega * ((K - j) % K);
            s_butterfly(a, len, at(j), at(K / 2 + j), exp, tmp);
        }
    }
}

/// Step (3) of Algorithm 2.4 which states:
///
/// "choose n' >= 2n/K + k, n' multiple of K"
///
/// Except, in digits.
///
/// We make n' the least possible n' satisfying the above that is also a
/// multiple of Digit::BITS.
//
//  With M in digits, 2n/K + k = 2 M Digit::BITS + k < (2 M + 1) Digit::BITS
//  since k < Digit::BITS.
pub(crate) fn fft_ndash(k: u32, M: usize) -> usize {
    debug_assert!(k >= 1);
    debug_assert!((k as usize) < BITS);
    let K = 1usize << k;
    // ndash * BITS multiple of K <==>  ndash multiple of K / gcd(K, BITS).
    let step = core::cmp::max(1, K / BITS);
    let ndash = 2 * M + 1;
    (ndash + step - 1) / step * step
}

/// Scratch size for s_fft_mul_mod()
pub(crate) fn fft_mul_mod_scratch_size(k: u32, M: usize) -> usize {
    fft_mul_mod_impl_scratch_size(k, M, false)
}

/// Scratch size for s_fft_square_mod()
pub(crate) fn fft_square_mod_scratch_size(k: u32, M: usize) -> usize {
    fft_mul_mod_impl_scratch_size(k, M, true)
}

fn fft_mul_mod_impl_scratch_size(k: u32, M: usize, square: bool) -> usize {
    let K = 1usize << k;
    let ndash = fft_ndash(k, M);
    let len = ndash + 1;
    // a       : K len
    // b       : K len, none if squaring
    // tmp     : 2 ndash + 1
    // product2: 2 len
    // temp_sum: (K - 1) M + len + 1
    // step (8): scratch of one product, or square, of len digits
    let (b, step_8) = if square {
        (0, square_scratch_size(len))
    } else {
        (K * len, aligned_scratch_size(len))
    };
    K * len + b + (2 * ndash + 1) + 2 * len + ((K - 1) * M + len + 1) + step_8
}

/// Used for the decomposition steps (1) and (2) of Algorithm 2.4, Brent and
/// Zimmermann.
///
/// aj corresponds to digits [j M, (j + 1) M) of A. For a_{K-1}, [(K - 1) M,
/// ...).
fn block(A: &[Digit], j: usize, K: usize, M: usize) -> &[Digit] {
    let lo = core::cmp::min(j * M, A.len());
    let hi = if j == K - 1 {
        A.len()
    } else {
        core::cmp::min((j + 1) * M, A.len())
    };
    &A[lo..hi]
}

/// Algorithm 2.4 FFTMulMod
/// In: 0 <= A, B < 2^n + 1, an integer K = 2^k such that n = M K
/// Out: C = A B mod (2^n + 1)
///
/// num_digits(A), num_digits(B) <= n + 1
/// num_digits(C) = n + 1
pub(crate) fn s_fft_mul_mod(
    C: &mut [Digit],
    A: &[Digit],
    B: &[Digit],
    k: u32,
    M: usize,
    scratch: &mut [Digit],
) {
    s_fft_mul_mod_impl(C, A, B, false, k, M, scratch);
}

/// Algorithm 2.4 FFTMulMod with A = B and output C = A^2 mod (2^n + 1)
pub(crate) fn s_fft_square_mod(
    C: &mut [Digit],
    A: &[Digit],
    k: u32,
    M: usize,
    scratch: &mut [Digit],
) {
    s_fft_mul_mod_impl(C, A, A, true, k, M, scratch);
}

fn s_fft_mul_mod_impl(
    C: &mut [Digit],
    A: &[Digit],
    B: &[Digit],
    square: bool,
    k: u32,
    M: usize,
    scratch: &mut [Digit],
) {
    debug_assert!(k >= 1 && M >= 1);

    let K = 1usize << k;
    let n = M * K;

    debug_assert_eq!(C.len(), n + 1);
    debug_assert!(A.len() <= n + 1 && B.len() <= n + 1);

    // (1) decompose A = sum_{j=0}^{K-1} a_j 2^{jM} with 0 <= a_j < 2^M,
    //     except 0 <= a_{K-1} <= 2^M
    // (2) decompose B similarly
    //
    // M a multiple of Digit::BITS such that
    // a_j = block(A, j, ..), b_j = block(B, j, ..).

    // (3) choose n' >= 2n/K + k, n' multiple of K; let θ = 2^{n'/K}, ω = θ^2
    let ndash = fft_ndash(k, M);

    debug_assert!(ndash * BITS >= 2 * M * BITS + k as usize);
    debug_assert!(ndash * BITS % K == 0);

    let log_theta = ndash * BITS / K;
    let log_omega = 2 * log_theta;

    let len = ndash + 1;
    let (a, scratch) = scratch.split_at_mut(K * len);
    let (b, scratch) = scratch.split_at_mut(if square { 0 } else { K * len });
    let (tmp, scratch) = scratch.split_at_mut(2 * ndash + 1);
    let (prod, scratch) = scratch.split_at_mut(2 * len);
    let (temp_sum, scratch) = scratch.split_at_mut((K - 1) * M + len + 1);

    // (4) for j from 0 to K - 1 do
    for j in 0..K {
        // (5) (a_j, b_j) <- (θ^j a_j, θ^j b_j) mod (2^n' + 1)
        let exp = j * log_theta;
        s_set_shl_mod(&mut a[j * len..][..len], block(A, j, K, M), exp, tmp);
        if !square {
            s_set_shl_mod(
                &mut b[j * len..][..len],
                block(B, j, K, M),
                exp,
                tmp,
            );
        }
    }

    // (6) a <- ForwardFFT(a, ω, K), b <- ForwardFFT(b, ω, K)
    s_forward_fft(a, len, 0, 1, K, log_omega, tmp);
    if !square {
        s_forward_fft(b, len, 0, 1, K, log_omega, tmp);
    }

    // (7) for j from 0 to K - 1 do
    for j in 0..K {
        // (8) c_j <- a_j b_j mod (2^n' + 1)
        // (c_j overwrites a_j)
        let aj = &mut a[j * len..][..len];
        if square {
            s_isquare_mod(aj, prod, scratch);
        } else {
            s_imul_mod(aj, &b[j * len..][..len], prod, scratch);
        }
    }

    // (9) c <- BackwardFFT(c, ω, K)
    // (vector c is stored in a)
    s_backward_fft(a, len, 0, 1, K, log_omega, tmp);

    // temp_sum used to sum c_j iteratively as each is computed. Two's
    // complement representation is used as c_j < 0 possible at step (13)
    temp_sum.fill(0);
    let (cj, tmp) = tmp.split_at_mut(len);
    // (10) for j from 0 to K - 1 do
    for j in 0..K {
        // (11) c_j <- c_j / (K θ^j) mod (2^n' + 1)
        //
        // 2^{2n'} = 1 ==> 1 / (K θ^j) = 2^{2n' - k - j n'/K}
        let exp = 2 * ndash * BITS - k as usize - j * log_theta;
        s_shl_mod(cj, &a[j * len..][..len], exp, tmp);
        // (12) if c_j >= (j + 1) 2^{2M} then
        //
        // i.e. if floor(c_j / 2^{2M}) = c_j[2 M:] >= j + 1 then
        let bound = [(j + 1) as Digit];
        let subtract = s_cmp(&cj[2 * M..], &bound) != Ordering::Less;
        if subtract {
            // (13) c_j <- c_j - (2^n' + 1)
            //
            // Since c_j in [1, 2^n'], MSD of c_j - 1 is 0. Setting it to
            // Digit::MAX subtracts 2^n' with wrapping.
            s_isub_digit(cj, 1);
            cj[ndash] = Digit::MAX;
            // c_j is now negative in two's complement, in len digits.
        }
        // (14) C = sum_{j=0}^{K-1} c_j 2^{jM}
        //
        // Add c_j 2^{jM} to temp_sum (with sign extension)
        s_iadd(&mut temp_sum[j * M..], cj);
        if subtract {
            s_isub_digit(&mut temp_sum[j * M + len..], 1);
        }
    }
    // sum in temp_sum. To complete, reduce sum modulo 2^n + 1.
    let negative = temp_sum[temp_sum.len() - 1] >> (Digit::BITS - 1) != 0;
    if negative {
        for d in temp_sum.iter_mut() {
            *d = !*d;
        }
        s_iadd_digit(temp_sum, 1);
    }
    // |sum| = lo + 2^n hi = lo - hi mod (2^n + 1)
    //
    // From Theorem 2.3.3 proof, we know
    // (j + 1 - K)2^{2M} <= cj < (j + 1)2^{2M}. Thus, |cj| < K 2^{2M} and
    // |sum| < 2 K 2^{(K + 1) M} = 2 K 2^n 2^M.
    // hi < 2 K 2^M and 2 K <= β ==> num_nonzero_digits(hi) <= M + 1.
    let (lo, hi) = temp_sum.split_at(n);
    let hi_len = core::cmp::min(hi.len(), M + 1);
    debug_assert!(hi[hi_len..].iter().all(|&d| d == 0));
    C[..n].copy_from_slice(lo);
    C[n] = 0;
    if s_isub(C, &hi[..hi_len]) {
        // C <- C + (2^n + 1) (with wrapping)
        s_iadd_digit(C, 1);
        C[n] = C[n].wrapping_add(1);
    }
    if negative {
        s_negate_mod(C);
    }
}

/// Cost estimate for len-digits product of two integers (in digit operation
/// units).
fn mul_cost(len: u64) -> u64 {
    if len <= MUL_KARATSUBA_CUTOFF as u64 {
        len * len
    } else if len <= MUL_TOOMCOOK3_CUTOFF as u64 {
        3 * mul_cost((len + 1) / 2) + 2 * len
    } else {
        5 * mul_cost((len + 2) / 3 + 1) + 10 * len
    }
}

/// Return (k, M) such that K = 2^k, n = M K >= len digits (i.e. for a product
/// of len digits). In other words, choose the transform for a product of len
/// digits; K = 2^k blocks of M digits each, with n = M K >= len.
///
/// Theorem 2.3.3 states that for 0 <= A, B < 2^n + 1, FFTMulMod returns
/// A B mod (2^n + 1) with O(n log n log log n) bit operations if
/// K = Θ(sqrt(n)).
///
/// Below, try k near log (sqrt(n)), choosing the k with least predicted cost
/// of executing Algorithm 2.4:
///
/// ```text
/// K mul_cost(ndash) + 5 K k ndash
/// ```
///
/// where K mul_cost(ndash) the K products modulo 2^n' + 1 of (8) and
/// 5 K k ndash the transforms of (6) and (9); each transform is K k / 2
/// butterfly operations and each butterfly operation involves several passes
/// across ndash digits. Since n' is rounded up to a multiple of K, ndash
/// depends on k.
/// Constants in mul_cost and the 5 below were fit using timings/benchmarking.
pub(crate) fn fft_parameters(len: usize) -> (u32, usize) {
    debug_assert!(len >= 1);
    // floor(log(len * BITS)) = floor(log(len)) + log(BITS)
    let log = usize::BITS - 1 - len.leading_zeros() + BITS.trailing_zeros();
    let k_min = core::cmp::max(1, (log / 2).saturating_sub(4));
    let k_max = core::cmp::min(log / 2 + 3, BITS as u32 - 1);
    let mut best = (k_min, (len + (1usize << k_min) - 1) >> k_min, u64::MAX);
    for k in k_min..=k_max {
        let K = 1usize << k;
        let M = (len + K - 1) / K;
        let ndash = fft_ndash(k, M) as u64;
        let cost =
            (K as u64).saturating_mul(mul_cost(ndash) + 5 * (k as u64) * ndash);
        if cost < best.2 {
            best = (k, M, cost);
        }
    }
    (best.0, best.1)
}

/// Step (8) either stays below the FFT cutoff or is on a shorter product. This
/// is the mechanism that makes the FFT and the scratch size functions
/// terminate.
fn step_8_is_smaller(k: u32, M: usize, len: usize, cutoff: usize) -> bool {
    let step_8_len = fft_ndash(k, M) + 1;
    step_8_len <= cutoff || 2 * step_8_len < len
}

/// Scratch size for s_mul_fft(), for a len-digits product.
pub(crate) fn fft_scratch_size(len: usize) -> usize {
    let (k, M) = fft_parameters(len);
    debug_assert!(step_8_is_smaller(k, M, len, MUL_FFT_CUTOFF));
    (M << k) + 1 + fft_mul_mod_scratch_size(k, M)
}

/// Scratch size for s_square_fft(), for a len-digits square.
pub(crate) fn fft_square_scratch_size(len: usize) -> usize {
    let (k, M) = fft_parameters(len);
    debug_assert!(step_8_is_smaller(k, M, len, MUL_SQUARE_FFT_CUTOFF));
    (M << k) + 1 + fft_square_mod_scratch_size(k, M)
}

/// r[0:len] = a * b where len = a.len() + b.len()
///
/// From p. 62 of Brent and Zimmermann: "To multiply two integers of at most n
/// bits, we first choose a suitable bit size m >= 2n. We consider the integers
/// as residues modulo (2^m + 1), then Algorithm FFTMulMod gives their integer
/// product".
///
/// "Bit size m" of the quote above corresponds to n of Algorithm 2.4. At least
/// len digits ==> a b < 2^n + 1.
pub(crate) fn s_mul_fft(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    let len = a.len() + b.len();
    debug_assert!(r.len() >= len);
    let (k, M) = fft_parameters(len);
    let (c, scratch) = scratch.split_at_mut((M << k) + 1);
    s_fft_mul_mod(c, a, b, k, M, scratch);
    r[..len].copy_from_slice(&c[..len]);
}

/// r[0:len] = a^2 where len = 2 a.len()
pub(crate) fn s_square_fft(
    r: &mut [Digit],
    a: &[Digit],
    scratch: &mut [Digit],
) {
    let len = 2 * a.len();
    debug_assert!(r.len() >= len);
    let (k, M) = fft_parameters(len);
    let (c, scratch) = scratch.split_at_mut((M << k) + 1);
    s_fft_square_mod(c, a, k, M, scratch);
    r[..len].copy_from_slice(&c[..len]);
}
