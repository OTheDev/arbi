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

    const CHUNK: usize = 8;
    let compl = Digit::BITS - shift;
    let mut carry: Digit = 0;
    let mut chunks = a.rchunks_exact_mut(CHUNK);
    if chunks.len() != 0 {
        let mut old = [0 as Digit; CHUNK];
        for chunk in &mut chunks {
            old.copy_from_slice(chunk);
            let out = s_shr(chunk, &old, shift);
            chunk[CHUNK - 1] |= carry;
            carry = out;
        }
    }
    for a_digit in chunks.into_remainder().iter_mut().rev() {
        let tmp = *a_digit;
        *a_digit = (tmp >> shift) | carry;
        carry = tmp << compl;
    }
    carry
}
