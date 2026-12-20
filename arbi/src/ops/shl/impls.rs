use crate::ops::add::impls::s_iadd_digit;
use crate::DDigit;
use crate::Digit;

#[allow(dead_code)]
pub(crate) fn s_shl(r: &mut [Digit], a: &[Digit], shift: u32) -> Digit {
    debug_assert!(shift > 0 && shift < Digit::BITS);
    debug_assert!(r.len() >= a.len());
    debug_assert!(!a.is_empty());
    let compl = Digit::BITS - shift;
    let n = a.len();
    // a 2^shift = sum_{all i} (a_i 2^shift mod β) β^i
    //           + sum_{all i} floor(a_i 2^shift / β) β^{i+1}
    // Digits over the two summations cover distinct bit indices.
    for (r_digit, &a_digit) in r[..n].iter_mut().zip(a) {
        *r_digit = a_digit << shift;
    }
    for (r_digit, &a_digit) in r[1..n].iter_mut().zip(a) {
        *r_digit |= a_digit >> compl;
    }
    a[n - 1] >> compl
}

#[allow(dead_code)]
pub(crate) fn s_ishl(a: &mut [Digit], shift: u32) -> Digit {
    debug_assert!(shift > 0 && shift < Digit::BITS);
    debug_assert!(!a.is_empty());

    const CHUNK: usize = 8;
    let compl = Digit::BITS - shift;
    let mut carry: Digit = 0;
    let mut chunks = a.chunks_exact_mut(CHUNK);
    if chunks.len() != 0 {
        let mut old = [0 as Digit; CHUNK];
        for chunk in &mut chunks {
            old.copy_from_slice(chunk);
            let out = s_shl(chunk, &old, shift);
            chunk[0] |= carry;
            carry = out;
        }
    }
    for a_digit in chunks.into_remainder() {
        let tmp = *a_digit;
        *a_digit = (tmp << shift) | carry;
        carry = tmp >> compl;
    }
    carry
}

/// r[0:m] += a[0:n] << shift, assuming m >= n
pub(crate) fn s_add_shl(r: &mut [Digit], a: &[Digit], shift: u32) -> Digit {
    debug_assert!(r.len() >= a.len());
    debug_assert!(shift > 0 && shift < Digit::BITS);
    debug_assert!(!a.is_empty());

    let mut carry: Digit = 0;
    let compl = Digit::BITS - shift;
    let mut hi = 0;
    for i in 0..a.len() {
        let lo = a[i];
        let shifted = hi | lo.wrapping_shl(shift);
        hi = lo.wrapping_shr(compl);
        let tmp = (r[i] as DDigit) + (shifted as DDigit) + (carry as DDigit);
        carry = (tmp >> Digit::BITS) as Digit;
        r[i] = tmp as Digit;
    }
    carry = carry.wrapping_add(hi);
    if carry != 0 {
        s_iadd_digit(&mut r[a.len()..], carry) as Digit
    } else {
        carry
    }
}
