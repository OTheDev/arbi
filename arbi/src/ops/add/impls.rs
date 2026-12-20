use crate::comparisons::s_cmp_normalized;
use crate::digits::{DigitBuf, Digits};
use crate::util::ArbiLikeView;
use crate::Arbi;
use crate::{DDigit, Digit};
use alloc::vec::Vec;
use core::cmp::Ordering;

/* Low-Level Addition Routines */

fn uaddc(r: &mut Digit, a: Digit, b: Digit, carry: &mut bool) {
    /* Original */
    // let tmp = a.wrapping_add(*carry as Digit);
    // *r = b.wrapping_add(tmp);
    // *carry = *r < b || tmp < a;

    /* Idea from Rust core's carrying_add() to use overflowing_add() twice.
     * Leads to noticeable speedup.
     */
    let (tmp, c1) = a.overflowing_add(b);
    let (tmp, c2) = tmp.overflowing_add(*carry as Digit);
    *r = tmp;
    *carry = c1 | c2;
}

/// a[0:n] += 1, true if overflow
pub(crate) fn s_inc(a: &mut [Digit]) -> bool {
    for digit in a {
        let tmp = digit.wrapping_add(1);
        if tmp >= *digit {
            // No overflow
            *digit = tmp;
            return false;
        }
        *digit = tmp;
    }
    true
}

/// a[0:n] += b, true if overflow
pub(crate) fn s_iadd_digit(a: &mut [Digit], b: Digit) -> bool {
    let (first, rest) = match a.split_first_mut() {
        Some(s) => s,
        None => return false,
    };
    let tmp = first.wrapping_add(b);
    let overflow = tmp < *first;
    *first = tmp;
    if overflow {
        s_inc(rest)
    } else {
        false
    }
}

/// a[0:n] += b[0:n], n the length of both slices, true if overflow
pub(crate) fn s_iadd_aligned(a: &mut [Digit], b: &[Digit]) -> bool {
    debug_assert_eq!(a.len(), b.len());

    /* Original */
    // let mut carry = false;
    // let mut tmp: Digit = 0;
    // for (a_digit, b_digit) in a.iter_mut().zip(b.iter()) {
    //     uaddc(&mut tmp, *a_digit, *b_digit, &mut carry);
    //     *a_digit = tmp;
    // }
    // carry

    let mut carry = false;
    let mut tmp: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut a_chunks = a.chunks_exact_mut(8);
    let mut b_chunks = b.chunks_exact(8);
    for (ad, bd) in (&mut a_chunks).zip(&mut b_chunks) {
        uaddc(&mut tmp, ad[0], bd[0], &mut carry);
        ad[0] = tmp;
        uaddc(&mut tmp, ad[1], bd[1], &mut carry);
        ad[1] = tmp;
        uaddc(&mut tmp, ad[2], bd[2], &mut carry);
        ad[2] = tmp;
        uaddc(&mut tmp, ad[3], bd[3], &mut carry);
        ad[3] = tmp;
        uaddc(&mut tmp, ad[4], bd[4], &mut carry);
        ad[4] = tmp;
        uaddc(&mut tmp, ad[5], bd[5], &mut carry);
        ad[5] = tmp;
        uaddc(&mut tmp, ad[6], bd[6], &mut carry);
        ad[6] = tmp;
        uaddc(&mut tmp, ad[7], bd[7], &mut carry);
        ad[7] = tmp;
    }
    // Remaining n mod 8 digits
    for (a_digit, b_digit) in a_chunks
        .into_remainder()
        .iter_mut()
        .zip(b_chunks.remainder())
    {
        uaddc(&mut tmp, *a_digit, *b_digit, &mut carry);
        *a_digit = tmp;
    }
    carry
}

/// Assuming m >= n, a[0:m] += b[0:n], true if overflow
pub(crate) fn s_iadd(a: &mut [Digit], b: &[Digit]) -> bool {
    assert!(a.len() >= b.len());
    if s_iadd_aligned(&mut a[..b.len()], b) {
        s_inc(&mut a[b.len()..])
    } else {
        false
    }
}

/// r[0:n] = a[0:n] + b, returns carry
pub(crate) fn s_add_digit(r: &mut [Digit], a: &[Digit], b: Digit) -> bool {
    debug_assert_eq!(r.len(), a.len());
    debug_assert!(!a.is_empty());
    let (tmp, mut carry) = a[0].overflowing_add(b);
    r[0] = tmp;
    let mut i = 1;
    while carry && i < a.len() {
        let (tmp, overflow) = a[i].overflowing_add(1);
        r[i] = tmp;
        carry = overflow;
        i += 1;
    }
    r[i..].copy_from_slice(&a[i..]);
    carry
}

/// r[0:n] = a[0:n] + b[0:n], returns carry
pub(crate) fn s_add_aligned(r: &mut [Digit], a: &[Digit], b: &[Digit]) -> bool {
    debug_assert_eq!(r.len(), a.len());
    debug_assert_eq!(r.len(), b.len());

    /* Original */
    // let mut carry = false;
    // for ((r_digit, a_digit), b_digit) in
    //     r.iter_mut().zip(a.iter()).zip(b.iter())
    // {
    //     uaddc(r_digit, *a_digit, *b_digit, &mut carry);
    // }
    // carry

    let mut carry = false;
    // Loop unrolled (8 digits per iteration)
    let mut r_chunks = r.chunks_exact_mut(8);
    let mut a_chunks = a.chunks_exact(8);
    let mut b_chunks = b.chunks_exact(8);
    for ((rd, ad), bd) in (&mut r_chunks).zip(&mut a_chunks).zip(&mut b_chunks)
    {
        uaddc(&mut rd[0], ad[0], bd[0], &mut carry);
        uaddc(&mut rd[1], ad[1], bd[1], &mut carry);
        uaddc(&mut rd[2], ad[2], bd[2], &mut carry);
        uaddc(&mut rd[3], ad[3], bd[3], &mut carry);
        uaddc(&mut rd[4], ad[4], bd[4], &mut carry);
        uaddc(&mut rd[5], ad[5], bd[5], &mut carry);
        uaddc(&mut rd[6], ad[6], bd[6], &mut carry);
        uaddc(&mut rd[7], ad[7], bd[7], &mut carry);
    }
    // Remaining n mod 8 digits
    for ((r_digit, a_digit), b_digit) in r_chunks
        .into_remainder()
        .iter_mut()
        .zip(a_chunks.remainder())
        .zip(b_chunks.remainder())
    {
        uaddc(r_digit, *a_digit, *b_digit, &mut carry);
    }
    carry
}

/// r[0:m] = a[0:m] + b[0:n], assumes m >= n, returns carry
#[allow(dead_code)]
pub(crate) fn s_add(r: &mut [Digit], a: &[Digit], b: &[Digit]) -> bool {
    debug_assert!(a.len() >= b.len());
    debug_assert_eq!(r.len(), a.len());
    let carry = s_add_aligned(&mut r[..b.len()], &a[..b.len()], b);
    if a.len() > b.len() {
        s_add_digit(&mut r[b.len()..], &a[b.len()..], carry as Digit)
    } else {
        carry
    }
}

/// r[0:n] = a[0:n] + b[0:n] + carry_in, returns carry_out
#[allow(dead_code)]
pub(crate) fn s_add_aligned_carry(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    carry_in: Digit,
) -> Digit {
    debug_assert_eq!(r.len(), a.len());
    debug_assert_eq!(r.len(), b.len());
    debug_assert!(carry_in <= 1, "carry_in must be 0 or 1");
    let mut carry = s_add_aligned(r, a, b) as Digit;
    carry += s_iadd_digit(r, carry_in) as Digit;
    carry
}

/* Low-Level Subtraction Routines */

#[inline(always)]
pub(crate) fn usubb(r: &mut Digit, a: Digit, b: Digit, borrow: &mut bool) {
    /* Original */
    // let tmp = a.wrapping_sub(b);
    // *r = tmp.wrapping_sub(*borrow as Digit);
    // *borrow = *r > tmp || tmp > a;

    /* Idea from Rust's core borrowing_sub() to use overflowing_sub() twice.
     * Leads to noticeable speedup.
     */
    let (tmp, b1) = a.overflowing_sub(b);
    let (tmp, b2) = tmp.overflowing_sub(*borrow as Digit);
    *r = tmp;
    *borrow = b1 | b2;
}

/// a[0:n] -= 1, true if borrow
pub(crate) fn s_dec(a: &mut [Digit]) -> bool {
    for digit in a {
        let tmp = digit.wrapping_sub(1);
        if *digit != 0 {
            // No borrow
            *digit = tmp;
            return false;
        }
        *digit = tmp;
    }
    true
}

/// a[0:n] -= b, true if borrow
pub(crate) fn s_isub_digit(a: &mut [Digit], b: Digit) -> bool {
    let (first, rest) = match a.split_first_mut() {
        Some(s) => s,
        None => return false,
    };
    let tmp = first.wrapping_sub(b);
    let borrow = *first < b;
    *first = tmp;
    if borrow {
        s_dec(rest)
    } else {
        false
    }
}

/// a[0:n] -= b[0:n], n the length of both slices, true if borrow
pub(crate) fn s_isub_aligned(a: &mut [Digit], b: &[Digit]) -> bool {
    debug_assert_eq!(a.len(), b.len());

    /* Original */
    // let mut borrow = false;
    // let mut tmp: Digit = 0;
    // for (a_digit, b_digit) in a.iter_mut().zip(b.iter()) {
    //     usubb(&mut tmp, *a_digit, *b_digit, &mut borrow);
    //     *a_digit = tmp;
    // }
    // borrow

    /* Trick: a - b = a + !b + 1 - β^n (for n digits) */

    let mut carry = true;
    let mut tmp: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut a_chunks = a.chunks_exact_mut(8);
    let mut b_chunks = b.chunks_exact(8);
    for (ad, bd) in (&mut a_chunks).zip(&mut b_chunks) {
        uaddc(&mut tmp, ad[0], !bd[0], &mut carry);
        ad[0] = tmp;
        uaddc(&mut tmp, ad[1], !bd[1], &mut carry);
        ad[1] = tmp;
        uaddc(&mut tmp, ad[2], !bd[2], &mut carry);
        ad[2] = tmp;
        uaddc(&mut tmp, ad[3], !bd[3], &mut carry);
        ad[3] = tmp;
        uaddc(&mut tmp, ad[4], !bd[4], &mut carry);
        ad[4] = tmp;
        uaddc(&mut tmp, ad[5], !bd[5], &mut carry);
        ad[5] = tmp;
        uaddc(&mut tmp, ad[6], !bd[6], &mut carry);
        ad[6] = tmp;
        uaddc(&mut tmp, ad[7], !bd[7], &mut carry);
        ad[7] = tmp;
    }
    // Remaining n mod 8 digits
    for (a_digit, b_digit) in a_chunks
        .into_remainder()
        .iter_mut()
        .zip(b_chunks.remainder())
    {
        uaddc(&mut tmp, *a_digit, !*b_digit, &mut carry);
        *a_digit = tmp;
    }
    !carry
}

/// a[0:n] = b[0:n] - a[0:n], n the length of both slices, true if borrow
pub(crate) fn s_isub_aligned_from_other(a: &mut [Digit], b: &[Digit]) -> bool {
    debug_assert_eq!(a.len(), b.len());

    /* Original */
    // let mut borrow = false;
    // let mut tmp: Digit = 0;
    // for (a_digit, b_digit) in a.iter_mut().zip(b.iter()) {
    //     usubb(&mut tmp, *b_digit, *a_digit, &mut borrow);
    //     *a_digit = tmp;
    // }
    // borrow

    /* Trick: b - a = b + !a + 1 - β^n (for n digits) */

    let mut carry = true;
    let mut tmp: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut a_chunks = a.chunks_exact_mut(8);
    let mut b_chunks = b.chunks_exact(8);
    for (ad, bd) in (&mut a_chunks).zip(&mut b_chunks) {
        uaddc(&mut tmp, bd[0], !ad[0], &mut carry);
        ad[0] = tmp;
        uaddc(&mut tmp, bd[1], !ad[1], &mut carry);
        ad[1] = tmp;
        uaddc(&mut tmp, bd[2], !ad[2], &mut carry);
        ad[2] = tmp;
        uaddc(&mut tmp, bd[3], !ad[3], &mut carry);
        ad[3] = tmp;
        uaddc(&mut tmp, bd[4], !ad[4], &mut carry);
        ad[4] = tmp;
        uaddc(&mut tmp, bd[5], !ad[5], &mut carry);
        ad[5] = tmp;
        uaddc(&mut tmp, bd[6], !ad[6], &mut carry);
        ad[6] = tmp;
        uaddc(&mut tmp, bd[7], !ad[7], &mut carry);
        ad[7] = tmp;
    }
    // Remaining n mod 8 digits
    for (a_digit, b_digit) in a_chunks
        .into_remainder()
        .iter_mut()
        .zip(b_chunks.remainder())
    {
        uaddc(&mut tmp, *b_digit, !*a_digit, &mut carry);
        *a_digit = tmp;
    }
    !carry
}

// TODO: rename.
/// Assuming m >= n, a[0:m] -= b[0:n], true if borrow (which implies b > a)
pub(crate) fn s_isub(a: &mut [Digit], b: &[Digit]) -> bool {
    assert!(a.len() >= b.len());
    if s_isub_aligned(&mut a[..b.len()], b) {
        s_dec(&mut a[b.len()..])
    } else {
        false
    }
}

// r[0:n] = a[0:n] - b, returns borrow
pub(crate) fn s_sub_digit(r: &mut [Digit], a: &[Digit], b: Digit) -> bool {
    debug_assert_eq!(r.len(), a.len());
    debug_assert!(!a.is_empty());
    let (tmp, mut borrow) = a[0].overflowing_sub(b);
    r[0] = tmp;
    let mut i = 1;
    while borrow && i < a.len() {
        let (tmp, overflow) = a[i].overflowing_sub(1);
        r[i] = tmp;
        borrow = overflow;
        i += 1;
    }
    r[i..].copy_from_slice(&a[i..]);
    borrow
}

/// r[0:n] = a[0:n] - b[0:n], returns borrow
pub(crate) fn s_sub_aligned(r: &mut [Digit], a: &[Digit], b: &[Digit]) -> bool {
    debug_assert_eq!(r.len(), a.len());
    debug_assert_eq!(r.len(), b.len());

    /* Original */
    // let mut borrow = false;
    // for ((r_digit, a_digit), b_digit) in
    //     r.iter_mut().zip(a.iter()).zip(b.iter())
    // {
    //     usubb(r_digit, *a_digit, *b_digit, &mut borrow);
    // }
    // borrow

    /* Trick: a - b = a + !b + 1 - β^n (for n digits) */

    let mut carry = true;
    let mut tmp: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut r_chunks = r.chunks_exact_mut(8);
    let mut a_chunks = a.chunks_exact(8);
    let mut b_chunks = b.chunks_exact(8);
    for ((rd, ad), bd) in (&mut r_chunks).zip(&mut a_chunks).zip(&mut b_chunks)
    {
        uaddc(&mut tmp, ad[0], !bd[0], &mut carry);
        rd[0] = tmp;
        uaddc(&mut tmp, ad[1], !bd[1], &mut carry);
        rd[1] = tmp;
        uaddc(&mut tmp, ad[2], !bd[2], &mut carry);
        rd[2] = tmp;
        uaddc(&mut tmp, ad[3], !bd[3], &mut carry);
        rd[3] = tmp;
        uaddc(&mut tmp, ad[4], !bd[4], &mut carry);
        rd[4] = tmp;
        uaddc(&mut tmp, ad[5], !bd[5], &mut carry);
        rd[5] = tmp;
        uaddc(&mut tmp, ad[6], !bd[6], &mut carry);
        rd[6] = tmp;
        uaddc(&mut tmp, ad[7], !bd[7], &mut carry);
        rd[7] = tmp;
    }
    // Remaining n mod 8 digits
    for ((r_digit, a_digit), b_digit) in r_chunks
        .into_remainder()
        .iter_mut()
        .zip(a_chunks.remainder())
        .zip(b_chunks.remainder())
    {
        uaddc(&mut tmp, *a_digit, !*b_digit, &mut carry);
        *r_digit = tmp;
    }
    !carry
}

/// r[0:m] = a[0:m] - b[0:n], assumes m >= n, returns borrow
pub(crate) fn s_sub(r: &mut [Digit], a: &[Digit], b: &[Digit]) -> bool {
    debug_assert!(a.len() >= b.len());
    debug_assert_eq!(r.len(), a.len());
    let borrow = s_sub_aligned(&mut r[..b.len()], &a[..b.len()], b);
    if a.len() > b.len() {
        s_sub_digit(&mut r[b.len()..], &a[b.len()..], borrow as Digit)
    } else {
        borrow
    }
}

/// r[0:n] = a[0:n] - b[0:n] - borrow_in, returns borrow_out
#[allow(dead_code)]
pub(crate) fn s_sub_aligned_borrow(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    borrow_in: Digit,
) -> Digit {
    debug_assert_eq!(r.len(), a.len());
    debug_assert_eq!(r.len(), b.len());
    debug_assert!(borrow_in <= 1, "borrow_in must be 0 or 1");
    let mut borrow = s_sub_aligned(r, a, b) as Digit;
    borrow += s_isub_digit(r, borrow_in) as Digit;
    borrow
}

/// a <- a + b, for magnitudes a and b
#[inline]
fn s_iadd_mag<V: DigitBuf>(a: &mut V, b: &[Digit]) {
    // We only allocate when necessary.
    if a.len() >= b.len() {
        if s_iadd(a, b) {
            a.push(1);
        }
    } else {
        let size = a.len();
        let carry = s_iadd_aligned(a, &b[..size]);
        a.extend_from_slice(&b[size..]);
        if carry && s_inc(&mut a[size..]) {
            a.push(1);
        }
    }
    a.trim();
}

/// a <- a - b, for magnitudes a >= b
#[inline]
fn s_isub_mag<V: DigitBuf>(a: &mut V, b: &[Digit]) {
    assert!(!s_isub(a, b));
    a.trim();
}

/// a <- b - a, for magnitudes a <= b
#[inline]
fn s_isub_mag_from_other<V: DigitBuf>(a: &mut V, b: &[Digit]) {
    assert!(b.len() >= a.len());
    let size = a.len();
    let borrow = s_isub_aligned_from_other(a, &b[..size]);
    a.extend_from_slice(&b[size..]);
    if borrow {
        assert!(!s_dec(&mut a[size..]));
    }
    a.trim();
}

/// a <- |(-1)^{a_neg} a + (-1)^{b_neg} b|, for magnitudes a and b without most
/// significant zero digits. Returns whether the sum is negative.
#[inline(always)]
fn s_iadd_signed<V: DigitBuf>(
    a: &mut V,
    a_neg: bool,
    b: &[Digit],
    b_neg: bool,
) -> bool {
    if a_neg == b_neg {
        // Case 1) x, y < 0 ==> x + y = (-|x|) + (-|y|) = -(|x| + |y|)
        // Case 2) x, y >= 0 ==> x + y = |x| + |y|
        // Same signs: add magnitudes, keep the sign
        s_iadd_mag(a, b);
        a_neg && !a.is_empty()
    } else {
        match s_cmp_normalized(a, b) {
            Ordering::Greater => {
                // |x| > |y|
                // x < 0, y >= 0 ==> x + y = -|x| + |y| = -(|x| - |y|) < 0
                // x >= 0, y < 0 ==> x + y = |x| - |y| > 0
                // Keep the sign of x
                s_isub_mag(a, b);
                a_neg
            }
            Ordering::Less => {
                // |x| < |y|
                // x < 0, y >= 0 ==> x + y = |y| - |x| > 0
                // x >= 0, y < 0 ==> x + y = -(|y| - |x|) < 0
                // Use the sign of y
                s_isub_mag_from_other(a, b);
                b_neg
            }
            Ordering::Equal => {
                // |x| = |y|
                a.clear();
                false
            }
        }
    }
}

/// a <- |(-1)^{a_neg} a + (-1)^{b_neg} b|, for a magnitude a without most
/// significant zero digits, and a digit b. Returns whether the sum is negative.
fn s_iadd_signed_digit_vec(
    a: &mut Vec<Digit>,
    a_neg: bool,
    b: Digit,
    b_neg: bool,
) -> bool {
    if a_neg == b_neg {
        // Same signs
        if a.is_empty() {
            if b != 0 {
                a.push(b);
            }
        } else if s_iadd_digit(a, b) {
            a.push(1);
        }
        return a_neg && !a.is_empty();
    }
    // Opposite signs
    match *a.as_slice() {
        [] => {
            if b != 0 {
                a.push(b);
            }
            b_neg && b != 0
        }
        [a_0] if a_0 <= b => {
            a.clear();
            if a_0 != b {
                a.push(b - a_0);
            }
            b_neg && a_0 != b
        }
        _ => {
            // |a| > b, no borrow out
            let borrow = s_isub_digit(a, b);
            debug_assert!(!borrow);
            DigitBuf::trim(a);
            a_neg
        }
    }
}

/// `s_iadd_mag()` for digits in a vector.
fn s_iadd_mag_vec(a: &mut Vec<Digit>, b: &[Digit]) {
    s_iadd_mag(a, b)
}

/// `s_isub_mag()` for digits in a vector.
#[inline(never)]
fn s_isub_mag_vec(a: &mut Vec<Digit>, b: &[Digit]) {
    s_isub_mag(a, b)
}

/// Return `true` if a > b can be told from their sizes or their most
/// significant digits, for magnitudes a and b without most significant zero
/// digits (i.e. normalized / trimmed).
#[inline(always)]
fn s_exceeds_at_a_glance(a: &[Digit], b: &[Digit]) -> bool {
    if a.len() != b.len() {
        return a.len() > b.len();
    }
    a.last() > b.last()
}

/// `s_iadd_signed()` for digits in a vector.
fn s_iadd_signed_vec(
    a: &mut Vec<Digit>,
    a_neg: bool,
    b: &[Digit],
    b_neg: bool,
) -> bool {
    s_iadd_signed(a, a_neg, b, b_neg)
}

/// `s_iadd_signed()` for inline digits.
fn s_iadd_signed_inline(
    a: &mut Digits,
    a_neg: bool,
    b: &[Digit],
    b_neg: bool,
) -> bool {
    s_iadd_signed(a, a_neg, b, b_neg)
}

#[inline(always)]
pub(crate) fn s_as_ddigit(digits: &[Digit]) -> Option<DDigit> {
    match *digits {
        [] => Some(0),
        [low] => Some(low as DDigit),
        [low, high] => Some(low as DDigit | ((high as DDigit) << Digit::BITS)),
        _ => None,
    }
}

/// Return the three digits (least significant first) of the magnitude of
/// (-1)^{a_neg} a + (-1)^{b_neg} b, and whether that integer is negative, for
/// the double digits a and b.
#[inline(always)]
fn s_add_signed_ddigits(
    a: DDigit,
    a_neg: bool,
    b: DDigit,
    b_neg: bool,
) -> ([Digit; 3], bool) {
    let digits = |low: DDigit, high: Digit| {
        [low as Digit, (low >> Digit::BITS) as Digit, high]
    };
    if a_neg == b_neg {
        let (sum, carry) = a.overflowing_add(b);
        (digits(sum, carry as Digit), a_neg)
    } else if a >= b {
        (digits(a - b, 0), a_neg && a != b)
    } else {
        (digits(b - a, 0), b_neg)
    }
}

/* Higher-Level Signed Addition/Subtraction */

impl Arbi {
    /// a + (-1)^{b_neg} b, for the double digit b, if a is stored inline. No
    /// memory allocation occurs unless the result has three digits.
    #[inline(always)]
    fn add_inline_ddigit(a: &Arbi, b: DDigit, b_neg: bool) -> Option<Arbi> {
        let (digits, neg) =
            s_add_signed_ddigits(a.vec.as_inline()?, a.is_negative(), b, b_neg);
        Some(Arbi::from_parts(Digits::from_three(digits), neg))
    }

    /// a + (-1)^{negate_b} b, if both are stored inline. No memory allocation
    /// occurs unless the result has three digits.
    #[inline(always)]
    pub(crate) fn add_inline(
        a: &Arbi,
        b: &Arbi,
        negate_b: bool,
    ) -> Option<Arbi> {
        Self::add_inline_ddigit(
            a,
            b.vec.as_inline()?,
            b.is_negative() ^ negate_b,
        )
    }

    /// self + other
    #[inline(always)]
    pub(crate) fn add_arbi_like_view(mut self, other: ArbiLikeView) -> Arbi {
        if let Some(sum) = s_as_ddigit(other.vec).and_then(|b| {
            Self::add_inline_ddigit(&self, b, other.is_negative())
        }) {
            return sum;
        }
        self.iadd_with_arbi_like_view(other);
        self
    }

    /// self - other
    #[inline(always)]
    pub(crate) fn sub_arbi_like_view(mut self, other: ArbiLikeView) -> Arbi {
        if let Some(difference) = s_as_ddigit(other.vec).and_then(|b| {
            Self::add_inline_ddigit(&self, b, !other.is_negative())
        }) {
            return difference;
        }
        self.isub_with_arbi_like_view(other);
        self
    }

    /// self += (-1)^{b_neg} b, for a magnitude b (normalized). `b_ddigit()` is
    /// b as a double digit, if it has at most two digits.
    #[inline(always)]
    fn iadd_signed(
        &mut self,
        b: &[Digit],
        b_ddigit: impl FnOnce() -> Option<DDigit>,
        b_neg: bool,
    ) {
        let a_neg = self.is_negative();
        if let Some(vec) = self.vec.as_mut_vec() {
            if let [digit] = *b {
                let neg = s_iadd_signed_digit_vec(vec, a_neg, digit, b_neg);
                self.set_negative(neg);
            } else if a_neg == b_neg {
                s_iadd_mag_vec(vec, b);
            } else {
                let neg = s_iadd_signed_vec(vec, a_neg, b, b_neg);
                self.set_negative(neg);
            }
        } else if let Some((digits, neg)) = self
            .vec
            .as_inline()
            .zip(b_ddigit())
            .map(|(a, b)| s_add_signed_ddigits(a, a_neg, b, b_neg))
        {
            // Both double digits
            self.vec.assign_three(digits);
            self.set_negative(neg);
        } else {
            let neg = s_iadd_signed_inline(&mut self.vec, a_neg, b, b_neg);
            self.set_negative(neg);
        }
    }

    /// self += (-1)^{negate} other
    #[inline(always)]
    pub(crate) fn iadd(&mut self, other: &Arbi, negate: bool) {
        let b_neg = other.is_negative() ^ negate;
        if let (Some(a), Some(b)) =
            (self.vec.as_inline(), other.vec.as_inline())
        {
            let (digits, neg) =
                s_add_signed_ddigits(a, self.is_negative(), b, b_neg);
            if self.vec.try_assign_three(digits) {
                self.set_negative(neg);
                return;
            }
        }
        self.iadd_general(other, b_neg)
    }

    /// self += (-1)^{b_neg} |other|
    fn iadd_general(&mut self, other: &Arbi, b_neg: bool) {
        let a_neg = self.is_negative();
        if let Some(vec) = self.vec.as_mut_vec() {
            if a_neg == b_neg {
                return s_iadd_mag_vec(vec, &other.vec);
            }
            if s_exceeds_at_a_glance(vec, &other.vec) {
                return s_isub_mag_vec(vec, &other.vec);
            }
        }
        self.iadd_signed_general(other, b_neg)
    }

    #[inline(never)]
    fn iadd_signed_general(&mut self, other: &Arbi, b_neg: bool) {
        let a_neg = self.is_negative();
        let neg = match self.vec.as_mut_vec() {
            Some(vec) => s_iadd_signed(vec, a_neg, &other.vec, b_neg),
            None => {
                s_iadd_signed_inline(&mut self.vec, a_neg, &other.vec, b_neg)
            }
        };
        self.set_negative(neg);
    }

    #[inline(always)]
    pub(crate) fn iadd_with_arbi_like_view(&mut self, other: ArbiLikeView) {
        self.iadd_signed(
            other.vec,
            || s_as_ddigit(other.vec),
            other.is_negative(),
        );
    }

    #[inline(always)]
    pub(crate) fn isub_with_arbi_like_view(&mut self, other: ArbiLikeView) {
        // x - y = x + (-y)
        self.iadd_signed(
            other.vec,
            || s_as_ddigit(other.vec),
            !other.is_negative(),
        );
    }

    /// a + (-1)^{negate_b} b, as a new integer with capacity for the result.
    #[inline(always)]
    pub(crate) fn add_ref(a: &Arbi, b: &Arbi, negate_b: bool) -> Arbi {
        match Self::add_inline(a, b, negate_b) {
            Some(result) => result,
            None => Self::add_ref_general(a, b, negate_b),
        }
    }

    fn add_ref_general(a: &Arbi, b: &Arbi, negate_b: bool) -> Arbi {
        let (a_neg, b_neg) = (a.is_negative(), b.is_negative() ^ negate_b);
        let (a, b): (&[Digit], &[Digit]) = (&a.vec, &b.vec);
        if a_neg == b_neg {
            // Same signs
            let (x, y) = if a.len() >= b.len() { (a, b) } else { (b, a) };
            let size = x.len();
            let mut vec = alloc::vec![0; size + 1];
            if s_add(&mut vec[..size], x, y) {
                vec[size] = 1;
            } else {
                vec.truncate(size);
            }
            let neg = a_neg && !vec.is_empty();
            return Arbi {
                vec: Digits::on_heap(vec, neg),
            };
        }
        // Opposite signs
        let (x, x_neg, y) = match s_cmp_normalized(a, b) {
            Ordering::Greater => (a, a_neg, b),
            Ordering::Less => (b, b_neg, a),
            Ordering::Equal => return Arbi::zero(),
        };
        let mut vec = alloc::vec![0; x.len()];
        let borrow = s_sub(&mut vec, x, y);
        debug_assert!(!borrow);
        DigitBuf::trim(&mut vec);
        Arbi {
            vec: Digits::on_heap(vec, x_neg),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_digit_into_short_vector() {
        let magnitudes: [&[Digit]; 8] = [
            &[],
            &[1],
            &[5],
            &[Digit::MAX - 1],
            &[Digit::MAX],
            &[0, 1],
            &[Digit::MAX, 1],
            &[Digit::MAX, Digit::MAX],
        ];
        let digits = [0, 1, 4, 5, 6, Digit::MAX - 1, Digit::MAX];
        for a in magnitudes {
            for a_neg in [false, true] {
                if a.is_empty() && a_neg {
                    continue;
                }
                for b in digits {
                    for b_neg in [false, true] {
                        let x = Arbi::from_slice(a, a_neg);
                        let y = Arbi::from_slice(&[b], b_neg && b != 0);
                        assert!(x.vec.as_inline().is_some());
                        let expected = &x + &y;

                        let mut vec = a.to_vec();
                        let neg =
                            s_iadd_signed_digit_vec(&mut vec, a_neg, b, b_neg);
                        assert_eq!(vec.as_slice(), &*expected.vec);
                        assert_eq!(neg, expected.is_negative());
                    }
                }
            }
        }
    }

    #[test]
    fn signed_digit_into_empty_vector_of_negative_sign() {
        // An empty magnitude flagged negative is still zero
        for b in [0, 1, Digit::MAX] {
            for b_neg in [false, true] {
                let mut vec: Vec<Digit> = Vec::new();
                let neg = s_iadd_signed_digit_vec(&mut vec, true, b, b_neg);
                let digit = [b];
                let expected: &[Digit] = if b == 0 { &[] } else { &digit };
                assert_eq!(vec.as_slice(), expected);
                assert_eq!(neg, b_neg && b != 0);
            }
        }
    }

    #[test]
    fn digit_into_empty_slice() {
        for b in [0, 1, Digit::MAX] {
            assert!(!s_iadd_digit(&mut [], b));
            assert!(!s_isub_digit(&mut [], b));
        }
    }

    #[test]
    fn aligned_with_carry_or_borrow_in() {
        const MAX: Digit = Digit::MAX;
        let operands: [(&[Digit], &[Digit]); 7] = [
            (&[0], &[0]),
            (&[MAX], &[0]),
            (&[MAX], &[MAX]),
            (&[5, 7], &[9, 2]),
            (&[MAX, MAX], &[0, 0]),
            (&[MAX, MAX, MAX], &[MAX, MAX, MAX]),
            (&[1, 0, MAX - 1], &[MAX, MAX, 1]),
        ];
        for (a, b) in operands {
            for (a, b) in [(a, b), (b, a)] {
                for c_in in [0, 1] {
                    // Digit by digit, in double digits
                    let mut sum = alloc::vec![0; a.len()];
                    let mut diff = alloc::vec![0; a.len()];
                    let (mut carry, mut borrow) = (c_in, c_in);
                    for i in 0..a.len() {
                        let t = a[i] as DDigit + b[i] as DDigit + carry;
                        sum[i] = t as Digit;
                        carry = t >> Digit::BITS;
                        let t = (a[i] as DDigit)
                            .wrapping_sub(b[i] as DDigit)
                            .wrapping_sub(borrow);
                        diff[i] = t as Digit;
                        borrow = (t >> Digit::BITS) & 1;
                    }

                    let mut r = alloc::vec![0; a.len()];
                    let carry_out =
                        s_add_aligned_carry(&mut r, a, b, c_in as Digit);
                    assert_eq!((r, carry_out as DDigit), (sum, carry));

                    let mut r = alloc::vec![0; a.len()];
                    let borrow_out =
                        s_sub_aligned_borrow(&mut r, a, b, c_in as Digit);
                    assert_eq!((r, borrow_out as DDigit), (diff, borrow));
                }
            }
        }
    }
}
