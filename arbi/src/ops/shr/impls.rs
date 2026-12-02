/*
Copyright 2025-2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use crate::Digit;

#[allow(dead_code)]
pub(crate) fn s_shr(r: &mut [Digit], a: &[Digit], shift: u32) -> Digit {
    debug_assert!(shift > 0 && shift < Digit::BITS);
    debug_assert!(r.len() >= a.len());
    debug_assert!(!a.is_empty());

    let compl = Digit::BITS - shift;
    let mut carry: Digit = 0;
    for (r_digit, &a_digit) in r[..a.len()].iter_mut().zip(a.iter()).rev() {
        *r_digit = (a_digit >> shift) | carry;
        carry = a_digit << compl;
    }
    carry
}

pub(crate) fn s_ishr(a: &mut [Digit], shift: u32) -> Digit {
    debug_assert!(shift > 0 && shift < Digit::BITS);
    debug_assert!(!a.is_empty());

    let compl = Digit::BITS - shift;
    let mut carry: Digit = 0;
    for a_digit in a.iter_mut().rev() {
        let tmp = *a_digit;
        *a_digit = (tmp >> shift) | carry;
        carry = tmp << compl;
    }
    carry
}
