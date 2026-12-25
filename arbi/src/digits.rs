//! Storage for the magnitude of an [`Arbi`](crate::Arbi) integer.
//!
//! [`Digits`] is a growable sequence of [`Digit`]s that behaves like a
//! `Vec<Digit>`, except that sequences of at most [`Digits::INLINE_CAPACITY`]
//! digits are stored inline, so that small integers need no memory allocation.

use crate::{DDigit, Digit};
use alloc::collections::TryReserveError;
use alloc::vec::Vec;
use core::fmt;
use core::ops::{Deref, DerefMut};

const INLINE_CAPACITY: usize = 2;

// The inline length is a `u16` so that, with the sign and `zero`, the fields
// ahead of `pad` fill exactly one 64-bit word.
#[allow(clippy::assertions_on_constants)]
const _: () = assert!(INLINE_CAPACITY <= u16::MAX as usize);

#[allow(clippy::assertions_on_constants)]
const _: () = assert!(INLINE_CAPACITY == 2);

#[derive(Clone)]
enum Storage {
    /// The digits are `buf[..len]`.
    ///
    /// `len <= INLINE_CAPACITY`. Unused digits, `buf[len..]`, are zero.
    ///
    /// `zero` and `pad` are zero.
    Inline {
        neg: bool,
        len: u16,
        #[allow(dead_code)]
        zero: u32,
        #[allow(dead_code)]
        pad: Digit,
        buf: [Digit; INLINE_CAPACITY],
    },
    /// The digits are the elements of the vector.
    ///
    /// `unused` and `zero` are zero.
    Heap {
        neg: bool,
        #[allow(dead_code)]
        unused: u16,
        #[allow(dead_code)]
        zero: u32,
        vec: Vec<Digit>,
    },
}

#[derive(Clone)]
pub(crate) struct Digits(Storage);

#[cfg(feature = "zeroize")]
impl zeroize::Zeroize for Digits {
    fn zeroize(&mut self) {
        match &mut self.0 {
            Storage::Inline { neg, len, buf, .. } => {
                buf.zeroize();
                len.zeroize();
                neg.zeroize();
            }
            Storage::Heap { neg, vec, .. } => {
                vec.zeroize();
                neg.zeroize();
            }
        }
    }
}

impl Digits {
    /// Number of digits that can be stored without a memory allocation.
    pub(crate) const INLINE_CAPACITY: usize = INLINE_CAPACITY;

    /// Return the sign.
    #[inline(always)]
    pub(crate) fn neg(&self) -> bool {
        match &self.0 {
            Storage::Inline { neg, .. } | Storage::Heap { neg, .. } => *neg,
        }
    }

    /// Set the sign.
    #[inline(always)]
    pub(crate) fn set_neg(&mut self, value: bool) {
        match &mut self.0 {
            Storage::Inline { neg, .. } | Storage::Heap { neg, .. } => {
                // Only written if it changes: see `Digits::trim()`.
                if *neg != value {
                    *neg = value;
                }
            }
        }
    }

    /// Replace the digits with those of `other`. The sign is unchanged.
    #[inline]
    pub(crate) fn set_digits(&mut self, mut other: Self) {
        other.set_neg(self.neg());
        *self = other;
    }

    /// Exchange the digits. Each keeps its original sign.
    #[inline]
    pub(crate) fn swap_digits(&mut self, other: &mut Self) {
        let (self_neg, other_neg) = (self.neg(), other.neg());
        core::mem::swap(self, other);
        self.set_neg(self_neg);
        other.set_neg(other_neg);
    }

    /// Exchange the digits with those in `vec`. Sign is unchanged.
    ///
    /// No digits are copied, and no memory is allocated, if the digits are not
    /// inline.
    #[inline]
    pub(crate) fn swap_with_vec(&mut self, vec: &mut Vec<Digit>) {
        match &mut self.0 {
            Storage::Heap { vec: digits, .. } => core::mem::swap(digits, vec),
            Storage::Inline { .. } => {
                let mut other = Self::from(core::mem::take(vec));
                self.swap_digits(&mut other);
                *vec = other.into();
            }
        }
    }

    /// Return an empty sequence. No memory allocation occurs.
    #[inline(always)]
    pub(crate) const fn new() -> Self {
        Self(Storage::Inline {
            neg: false,
            len: 0,
            zero: 0,
            pad: 0,
            buf: [0; INLINE_CAPACITY],
        })
    }

    #[inline(always)]
    pub(crate) const fn from_nonzero_digit(digit: Digit, neg: bool) -> Self {
        assert!(digit != 0);
        Self(Storage::Inline {
            neg,
            len: 1,
            zero: 0,
            pad: 0,
            buf: [digit, 0],
        })
    }

    /// Return the digits `buf[..len]` with the sign `neg`, stored inline.
    ///
    /// `buf[len..]` must be zero. If `len > 0`, `buf[len - 1]` must be nonzero.
    #[inline(always)]
    pub(crate) const fn from_inline_parts(
        buf: [Digit; INLINE_CAPACITY],
        len: usize,
        neg: bool,
    ) -> Self {
        assert!(len <= INLINE_CAPACITY);
        Self(Storage::Inline {
            neg,
            len: len as u16,
            zero: 0,
            pad: 0,
            buf,
        })
    }

    /// Return an empty sequence with space for at least `capacity` digits.
    ///
    /// No memory allocation occurs if `capacity <= Digits::INLINE_CAPACITY`.
    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        if capacity <= INLINE_CAPACITY {
            Self::new()
        } else {
            Self::from(Vec::with_capacity(capacity))
        }
    }

    /// Return a copy of `digits` that, if it has to be allocated, has room for
    /// `spare` more digits.
    ///
    /// No memory allocation occurs if `digits` fits inline.
    #[inline]
    pub(crate) fn from_slice_with_spare(
        digits: &[Digit],
        spare: usize,
    ) -> Self {
        if digits.len() <= INLINE_CAPACITY {
            let mut buf = [0; INLINE_CAPACITY];
            for (to, from) in buf.iter_mut().zip(digits) {
                *to = *from;
            }
            Self(Storage::Inline {
                neg: false,
                len: digits.len() as u16,
                zero: 0,
                pad: 0,
                buf,
            })
        } else {
            let mut vec = Vec::with_capacity(digits.len() + spare);
            vec.extend_from_slice(digits);
            Self::from(vec)
        }
    }

    /// Return zero if and only if the digits are stored inline and the sign
    /// is unset.
    #[inline(always)]
    pub(crate) fn heap_or_neg(&self) -> u16 {
        let heap = !matches!(self.0, Storage::Inline { .. });
        heap as u16 | ((self.neg() as u16) << 8)
    }

    /// Return the vector holding the digits, if they are not inline.
    #[inline(always)]
    pub(crate) fn as_vec(&self) -> Option<&Vec<Digit>> {
        match &self.0 {
            Storage::Inline { .. } => None,
            Storage::Heap { vec, .. } => Some(vec),
        }
    }

    /// Return the vector holding the digits, if they are not inline.
    #[inline(always)]
    pub(crate) fn as_mut_vec(&mut self) -> Option<&mut Vec<Digit>> {
        match &mut self.0 {
            Storage::Inline { .. } => None,
            Storage::Heap { vec, .. } => Some(vec),
        }
    }

    /// Return the digits as a double digit, if they are inline.
    #[inline(always)]
    pub(crate) fn as_inline(&self) -> Option<DDigit> {
        match &self.0 {
            Storage::Inline { buf, .. } => {
                Some(buf[0] as DDigit | ((buf[1] as DDigit) << Digit::BITS))
            }
            Storage::Heap { .. } => None,
        }
    }

    /// Return the three given digits (least significant first), normalized.
    ///
    /// No memory allocation occurs unless the third is nonzero.
    #[inline(always)]
    pub(crate) fn from_three(digits: [Digit; 3]) -> Self {
        if three_len(&digits) > INLINE_CAPACITY {
            return Self::from_slice_with_spare(&digits, 0);
        }
        let mut buf = [0; INLINE_CAPACITY];
        for (to, from) in buf.iter_mut().zip(digits) {
            *to = from;
        }
        Self(Storage::Inline {
            neg: false,
            len: three_len(&digits) as u16,
            zero: 0,
            pad: 0,
            buf,
        })
    }

    #[inline(always)]
    pub(crate) fn on_heap(vec: Vec<Digit>, neg: bool) -> Self {
        Self(Storage::Heap {
            neg,
            unused: 0,
            zero: 0,
            vec,
        })
    }

    #[inline(always)]
    pub(crate) fn clone_inline(&self, neg: bool) -> Option<Self> {
        match &self.0 {
            Storage::Inline { len, buf, .. } => Some(Self(Storage::Inline {
                neg,
                len: *len,
                zero: 0,
                pad: 0,
                buf: *buf,
            })),
            Storage::Heap { .. } => None,
        }
    }

    /// Return a copy with the sign `neg` that, if it has to be allocated, has
    /// space for `spare` more digits.
    ///
    /// No memory allocation occurs if the digits fit inline.
    #[inline]
    pub(crate) fn clone_with_spare(&self, spare: usize, neg: bool) -> Self {
        match &self.0 {
            Storage::Inline { len, buf, .. } => Self(Storage::Inline {
                neg,
                len: *len,
                zero: 0,
                pad: 0,
                buf: *buf,
            }),
            Storage::Heap { vec, .. } => {
                let mut copy = Self::from_slice_with_spare(vec, spare);
                copy.set_neg(neg);
                copy
            }
        }
    }

    #[inline(always)]
    pub(crate) fn try_assign_three(&mut self, digits: [Digit; 3]) -> bool {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } if digits[2] == 0 => {
                for (to, from) in buf.iter_mut().zip(digits) {
                    *to = from;
                }
                let new_len = three_len(&digits) as u16;
                // Only written if it changes... see `Digits::trim()`.
                if *len != new_len {
                    *len = new_len;
                }
                true
            }
            _ => false,
        }
    }

    /// Replace the digits with the three given (least significant first),
    /// normalized.
    ///
    /// No memory allocation occurs if there is space for them.
    #[inline(always)]
    pub(crate) fn assign_three(&mut self, digits: [Digit; 3]) {
        let new_len = three_len(&digits);
        match &mut self.0 {
            Storage::Inline { len, buf, .. } if new_len <= INLINE_CAPACITY => {
                for (to, from) in buf.iter_mut().zip(digits) {
                    *to = from;
                }
                // Only written if it changes... see `Digits::trim()`.
                if *len != new_len as u16 {
                    *len = new_len as u16;
                }
            }
            Storage::Inline { .. } => {
                self.clear();
                self.extend_from_slice(&digits[..new_len]);
            }
            Storage::Heap { vec, .. } => {
                vec.clear();
                vec.extend_from_slice(&digits[..new_len]);
            }
        }
    }

    /// Return the number of digits that can be held without reallocating.
    #[inline]
    pub(crate) fn capacity(&self) -> usize {
        match &self.0 {
            Storage::Inline { .. } => INLINE_CAPACITY,
            Storage::Heap { vec, .. } => vec.capacity(),
        }
    }

    /// Return the vector holding the digits, first moving them to one with
    /// room for at least `min_capacity` digits if they are inline.
    ///
    /// Allocation failures are handled as in [`Vec::reserve()`].
    #[inline]
    fn heap(&mut self, min_capacity: usize) -> &mut Vec<Digit> {
        if let Storage::Inline { .. } = self.0 {
            if self.spill(min_capacity, false).is_err() {
                reserve_failed(min_capacity);
            }
        }
        match &mut self.0 {
            Storage::Heap { vec, .. } => vec,
            Storage::Inline { .. } => unreachable!(),
        }
    }

    /// Move inline digits to a new vector with room for at least
    /// `min_capacity` digits (as close to exactly as [`Vec`] allows, if
    /// `exact`). Nothing changes if the memory cannot be allocated.
    ///
    /// Hot function. This is how every integer that does not fit inline
    /// starts.
    fn spill(
        &mut self,
        min_capacity: usize,
        exact: bool,
    ) -> Result<(), TryReserveError> {
        let inline = match self.0 {
            Storage::Inline { neg, .. } => {
                let mut heap = Self::from(Vec::new());
                heap.set_neg(neg);
                core::mem::replace(self, heap)
            }
            Storage::Heap { .. } => return Ok(()),
        };
        let vec = match &mut self.0 {
            Storage::Heap { vec, .. } => vec,
            Storage::Inline { .. } => unreachable!(),
        };
        let reserved = if exact {
            vec.try_reserve_exact(min_capacity)
        } else {
            vec.try_reserve(min_capacity)
        };
        match reserved {
            Ok(()) => vec.extend_from_slice(&inline),
            Err(_) => *self = inline,
        }
        reserved
    }

    /// See [`Vec::reserve()`].
    #[inline]
    pub(crate) fn reserve(&mut self, additional: usize) {
        match &mut self.0 {
            Storage::Inline { len, .. } => {
                let needed = (*len as usize).saturating_add(additional);
                if needed > INLINE_CAPACITY {
                    self.heap(needed);
                }
            }
            Storage::Heap { vec, .. } => vec.reserve(additional),
        }
    }

    /// See [`Vec::try_reserve_exact()`].
    #[inline]
    pub(crate) fn try_reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), TryReserveError> {
        match &mut self.0 {
            Storage::Inline { len, .. } => {
                let needed = (*len as usize).saturating_add(additional);
                if needed > INLINE_CAPACITY {
                    self.spill(needed, true)?;
                }
                Ok(())
            }
            Storage::Heap { vec, .. } => vec.try_reserve_exact(additional),
        }
    }

    /// Shrink the capacity with a lower bound, like [`Vec::shrink_to()`].
    ///
    /// The digits move inline, freeing the allocation, if both the digits and
    /// `min_capacity` fit.
    pub(crate) fn shrink_to(&mut self, min_capacity: usize) {
        if let Storage::Heap { neg, vec, .. } = &mut self.0 {
            if vec.len().max(min_capacity) <= INLINE_CAPACITY {
                let mut inline = Self::new();
                inline.extend_from_slice(vec);
                inline.set_neg(*neg);
                *self = inline;
            } else {
                vec.shrink_to(min_capacity);
            }
        }
    }

    /// See [`Vec::clear()`].
    #[inline]
    pub(crate) fn clear(&mut self) {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } => {
                *buf = [0; INLINE_CAPACITY];
                *len = 0;
            }
            Storage::Heap { vec, .. } => vec.clear(),
        }
    }

    /// See [`Vec::truncate()`].
    #[inline]
    pub(crate) fn truncate(&mut self, new_len: usize) {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } => {
                if new_len < *len as usize {
                    for digit in buf.iter_mut().skip(new_len) {
                        *digit = 0;
                    }
                    *len = new_len as u16;
                }
            }
            Storage::Heap { vec, .. } => vec.truncate(new_len),
        }
    }

    /// Remove the most significant digits that are zero, so that the last
    /// digit, if there is one, is nonzero.
    #[inline]
    pub(crate) fn trim(&mut self) {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } => {
                while let Some(n) = inline_len(*len).checked_sub(1) {
                    if buf[n] != 0 {
                        break;
                    }
                    *len = n as u16;
                }
            }
            Storage::Heap { vec, .. } => DigitBuf::trim(vec),
        }
    }

    /// See [`Vec::resize()`].
    #[inline]
    pub(crate) fn resize(&mut self, new_len: usize, value: Digit) {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } if new_len <= INLINE_CAPACITY => {
                // A loop over the whole (short) buffer, which can be unrolled
                for (i, digit) in buf.iter_mut().enumerate() {
                    if i >= new_len {
                        *digit = 0;
                    } else if i >= *len as usize {
                        *digit = value;
                    }
                }
                *len = new_len as u16;
            }
            _ => self.heap(new_len).resize(new_len, value),
        }
    }

    /// See [`Vec::push()`].
    #[inline]
    pub(crate) fn push(&mut self, digit: Digit) {
        match &mut self.0 {
            Storage::Inline { len, buf, .. }
                if (*len as usize) < INLINE_CAPACITY =>
            {
                buf[*len as usize] = digit;
                *len += 1;
            }
            _ => self.heap(INLINE_CAPACITY + 1).push(digit),
        }
    }

    /// See [`Vec::pop()`].
    #[inline]
    pub(crate) fn pop(&mut self) -> Option<Digit> {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } => {
                if *len == 0 {
                    return None;
                }
                // The digit that is given up is zeroed: see the invariants
                let last = inline_len(*len) - 1;
                let digit = buf[last];
                buf[last] = 0;
                *len = last as u16;
                Some(digit)
            }
            Storage::Heap { vec, .. } => vec.pop(),
        }
    }

    /// See [`Vec::extend_from_slice()`].
    #[inline]
    pub(crate) fn extend_from_slice(&mut self, digits: &[Digit]) {
        let new_len = self.len().saturating_add(digits.len());
        match &mut self.0 {
            Storage::Inline { len, buf, .. } if new_len <= INLINE_CAPACITY => {
                for (to, from) in buf.iter_mut().skip(*len as usize).zip(digits)
                {
                    *to = *from;
                }
                *len = new_len as u16;
            }
            _ => self.heap(new_len).extend_from_slice(digits),
        }
    }
}

impl Extend<Digit> for Digits {
    #[inline]
    fn extend<I: IntoIterator<Item = Digit>>(&mut self, iter: I) {
        let iter = iter.into_iter();
        let min_len = self.len().saturating_add(iter.size_hint().0);
        match &mut self.0 {
            Storage::Inline { .. } if min_len <= INLINE_CAPACITY => {
                iter.for_each(|digit| self.push(digit));
            }
            _ => self.heap(min_len).extend(iter),
        }
    }
}

/// What [`Digits`] and `Vec<Digit>` have in common, for routines that change
/// the number of digits and are to work on either.
pub(crate) trait DigitBuf:
    DerefMut<Target = [Digit]> + Extend<Digit>
{
    /// See [`Vec::push()`].
    fn push(&mut self, digit: Digit);

    /// See [`Vec::resize()`].
    fn resize(&mut self, new_len: usize, value: Digit);

    /// See [`Vec::reserve()`].
    fn reserve(&mut self, additional: usize);

    /// See [`Vec::extend_from_slice()`].
    fn extend_from_slice(&mut self, digits: &[Digit]);

    /// See [`Vec::clear()`].
    fn clear(&mut self);

    /// Remove the most significant digits that are zero.
    fn trim(&mut self);
}

impl DigitBuf for Digits {
    #[inline(always)]
    fn push(&mut self, digit: Digit) {
        Digits::push(self, digit);
    }

    #[inline(always)]
    fn resize(&mut self, new_len: usize, value: Digit) {
        Digits::resize(self, new_len, value);
    }

    #[inline(always)]
    fn reserve(&mut self, additional: usize) {
        Digits::reserve(self, additional);
    }

    #[inline(always)]
    fn extend_from_slice(&mut self, digits: &[Digit]) {
        Digits::extend_from_slice(self, digits);
    }

    #[inline(always)]
    fn clear(&mut self) {
        Digits::clear(self);
    }

    #[inline(always)]
    fn trim(&mut self) {
        Digits::trim(self);
    }
}

impl DigitBuf for Vec<Digit> {
    #[inline(always)]
    fn push(&mut self, digit: Digit) {
        Vec::push(self, digit);
    }

    #[inline(always)]
    fn resize(&mut self, new_len: usize, value: Digit) {
        Vec::resize(self, new_len, value);
    }

    #[inline(always)]
    fn reserve(&mut self, additional: usize) {
        Vec::reserve(self, additional);
    }

    #[inline(always)]
    fn extend_from_slice(&mut self, digits: &[Digit]) {
        Vec::extend_from_slice(self, digits);
    }

    #[inline(always)]
    fn clear(&mut self) {
        Vec::clear(self);
    }

    #[inline(always)]
    fn trim(&mut self) {
        while let Some(&0) = self.last() {
            self.pop();
        }
    }
}

/// Fail as [`Vec::reserve()`] does when it cannot allocate memory for
/// `capacity` digits.
#[cold]
#[inline(never)]
fn reserve_failed(capacity: usize) -> ! {
    Vec::<Digit>::new().reserve(capacity);
    unreachable!("memory for {capacity} digits was just reported unavailable")
}

/// The number of digits in `digits` (least significant first), less the most
/// significant ones that are zero.
#[inline(always)]
fn three_len(digits: &[Digit; 3]) -> usize {
    if digits[2] != 0 {
        3
    } else if digits[1] != 0 {
        2
    } else {
        usize::from(digits[0] != 0)
    }
}

/// The inline length as a `usize`.
#[inline(always)]
fn inline_len(len: u16) -> usize {
    // Help compiler see len inbounds
    core::cmp::min(len as usize, INLINE_CAPACITY)
}

impl Default for Digits {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for Digits {
    type Target = [Digit];

    #[inline(always)]
    fn deref(&self) -> &[Digit] {
        match &self.0 {
            Storage::Inline { len, buf, .. } => &buf[..inline_len(*len)],
            Storage::Heap { vec, .. } => vec,
        }
    }
}

impl DerefMut for Digits {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [Digit] {
        match &mut self.0 {
            Storage::Inline { len, buf, .. } => &mut buf[..inline_len(*len)],
            Storage::Heap { vec, .. } => vec,
        }
    }
}

impl fmt::Debug for Digits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl PartialEq for Digits {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl Eq for Digits {}

impl From<Vec<Digit>> for Digits {
    #[inline(always)]
    fn from(vec: Vec<Digit>) -> Self {
        Self(Storage::Heap {
            neg: false,
            unused: 0,
            zero: 0,
            vec,
        })
    }
}

impl From<Digits> for Vec<Digit> {
    #[inline]
    fn from(digits: Digits) -> Self {
        match digits.0 {
            Storage::Inline { .. } => digits.to_vec(),
            Storage::Heap { vec, .. } => vec,
        }
    }
}

impl FromIterator<Digit> for Digits {
    #[inline]
    fn from_iter<I: IntoIterator<Item = Digit>>(iter: I) -> Self {
        let mut digits = Self::new();
        digits.extend(iter);
        digits
    }
}

impl<'a> IntoIterator for &'a Digits {
    type Item = &'a Digit;
    type IntoIter = core::slice::Iter<'a, Digit>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::test::{get_seedable_rng, Rng};

    fn is_inline(digits: &Digits) -> bool {
        matches!(digits.0, Storage::Inline { .. })
    }

    #[test]
    fn behaves_like_vec() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..2000 {
            let mut digits = Digits::new();
            let mut model: Vec<Digit> = Vec::new();
            for _ in 0..40 {
                let len = rng.gen_range(0..=2 * INLINE_CAPACITY + 1);
                match rng.gen_range(0..12) {
                    0 => {
                        let digit = rng.gen();
                        digits.push(digit);
                        model.push(digit);
                    }
                    1 => assert_eq!(digits.pop(), model.pop()),
                    2 => {
                        let value = rng.gen();
                        digits.resize(len, value);
                        model.resize(len, value);
                    }
                    3 => {
                        digits.truncate(len);
                        model.truncate(len);
                    }
                    4 => {
                        let more: Vec<Digit> =
                            (0..len).map(|_| rng.gen()).collect();
                        digits.extend_from_slice(&more);
                        model.extend_from_slice(&more);
                    }
                    5 => {
                        let more: Vec<Digit> =
                            (0..len).map(|_| rng.gen()).collect();
                        if rng.gen() {
                            // Length known in advance
                            digits.extend(more.iter().copied());
                        } else {
                            digits
                                .extend(more.iter().copied().filter(|_| true));
                        }
                        model.extend(more);
                    }
                    6 => {
                        digits.reserve(len);
                        assert!(digits.capacity() >= digits.len() + len);
                    }
                    7 => {
                        digits.try_reserve_exact(len).unwrap();
                        assert!(digits.capacity() >= digits.len() + len);
                    }
                    8 => {
                        let (inline, capacity) =
                            (is_inline(&digits), digits.capacity());
                        digits.shrink_to(len);
                        assert!(digits.capacity() >= len.min(capacity));
                        assert!(digits.capacity() <= capacity);
                        assert_eq!(
                            is_inline(&digits),
                            inline || len.max(model.len()) <= INLINE_CAPACITY
                        );
                    }
                    9 => {
                        let n = len.min(model.len());
                        digits[..n].fill(0);
                        model[..n].fill(0);
                        digits.reverse();
                        model.reverse();
                        digits.trim();
                        while let Some(&0) = model.last() {
                            model.pop();
                        }
                    }
                    10 => {
                        let three: [Digit; 3] = [
                            rng.gen(),
                            rng.gen::<Digit>() * rng.gen_range(0..2),
                            rng.gen::<Digit>() * rng.gen_range(0..2),
                        ];
                        let (inline, capacity) =
                            (is_inline(&digits), digits.capacity());
                        digits.assign_three(three);
                        if !inline || three[2] == 0 {
                            assert_eq!(digits.capacity(), capacity);
                        }
                        model.clear();
                        model.extend_from_slice(&three);
                        while let Some(&0) = model.last() {
                            model.pop();
                        }
                    }
                    _ => {
                        if rng.gen_range(0..4) == 0 {
                            digits.clear();
                            model.clear();
                        }
                    }
                }
                assert_eq!(&*digits, &*model);
                if let Storage::Inline { len, buf, .. } = &digits.0 {
                    assert!(buf[*len as usize..].iter().all(|&d| d == 0));
                    let ddigit =
                        model.iter().rev().fold(0, |acc: DDigit, &d| {
                            (acc << Digit::BITS) | d as DDigit
                        });
                    assert_eq!(digits.as_inline(), Some(ddigit));
                } else {
                    assert_eq!(digits.as_inline(), None);
                }
                assert!(digits.capacity() >= digits.len());
                assert!(digits.capacity() >= INLINE_CAPACITY);
                if digits.len() > INLINE_CAPACITY {
                    assert!(!is_inline(&digits));
                }
                assert_eq!(digits.clone(), digits);
            }
            assert_eq!(Vec::from(digits), model);
        }
    }

    #[test]
    fn short_sequences_are_not_allocated() {
        let all: Vec<Digit> = (1..=INLINE_CAPACITY as Digit + 1).collect();
        for len in 0..=INLINE_CAPACITY {
            let short = &all[..len];

            let mut digits = Digits::with_capacity(len);
            assert!(is_inline(&digits));
            digits.extend_from_slice(short);
            assert!(is_inline(&digits));
            assert_eq!(&*digits, short);
            assert_eq!(digits.capacity(), INLINE_CAPACITY);

            let digits = Digits::from_slice_with_spare(short, 5);
            assert!(is_inline(&digits));
            assert_eq!(&*digits, short);

            let digits: Digits = short.iter().copied().collect();
            assert!(is_inline(&digits));
            assert_eq!(&*digits, short);

            let mut digits = Digits::new();
            digits.resize(len, 7);
            digits.reserve(INLINE_CAPACITY - len);
            digits.try_reserve_exact(INLINE_CAPACITY - len).unwrap();
            assert!(is_inline(&digits));
            assert!(digits.iter().all(|&digit| digit == 7));
            assert_eq!(digits.len(), len);
        }
    }

    #[test]
    fn long_sequences_are_allocated_with_the_requested_capacity() {
        let long: Vec<Digit> = (1..=INLINE_CAPACITY as Digit + 1).collect();

        let digits = Digits::with_capacity(INLINE_CAPACITY + 1);
        assert!(!is_inline(&digits));
        assert!(digits.is_empty());
        assert_eq!(digits.capacity(), INLINE_CAPACITY + 1);

        let digits = Digits::from_slice_with_spare(&long, 5);
        assert_eq!(&*digits, &*long);
        assert_eq!(digits.capacity(), long.len() + 5);

        let mut digits = Digits::from_slice_with_spare(&long[..1], 0);
        digits.try_reserve_exact(INLINE_CAPACITY + 10).unwrap();
        assert_eq!(&*digits, &long[..1]);
        assert_eq!(digits.capacity(), INLINE_CAPACITY + 11);
    }

    #[test]
    fn digits_stay_allocated_until_asked_to_shrink() {
        let mut digits = Digits::with_capacity(100);
        digits.push(1);
        digits.clear();
        digits.push(2);
        digits.truncate(0);
        digits.trim();
        assert_eq!(digits.capacity(), 100);
        digits.shrink_to(INLINE_CAPACITY + 1);
        assert_eq!(digits.capacity(), INLINE_CAPACITY + 1);
        digits.push(3);
        digits.shrink_to(0);
        assert!(is_inline(&digits));
        assert_eq!(&*digits, &[3]);
    }

    #[test]
    fn vector_is_taken_over_as_is() {
        let mut vec: Vec<Digit> = Vec::with_capacity(50);
        vec.push(9);
        let pointer = vec.as_ptr();
        let digits = Digits::from(vec);
        assert_eq!(digits.capacity(), 50);
        let vec = Vec::from(digits);
        assert_eq!(vec.as_ptr(), pointer);
        assert_eq!(vec, [9]);
    }

    #[test]
    fn failed_reservation_changes_nothing() {
        let mut digits = Digits::from_slice_with_spare(&[1, 2], 0);
        assert!(digits.try_reserve_exact(usize::MAX).is_err());
        assert!(is_inline(&digits));
        assert_eq!(&*digits, &[1, 2]);
    }

    #[test]
    fn clone_with_spare_keeps_digits_and_sets_sign() {
        for digits in [&[][..], &[7], &[7, 8], &[7, 8, 9]] {
            for neg in [false, true] {
                let original = Digits::from_slice_with_spare(digits, 0);
                let clone = original.clone_with_spare(3, neg);
                assert_eq!(&*clone, digits);
                assert_eq!(clone.neg(), neg);
                assert_eq!(is_inline(&clone), is_inline(&original));
                if !is_inline(&clone) {
                    assert!(clone.capacity() >= digits.len() + 3);
                }
                assert_eq!(
                    alloc::format!("{:?}", clone),
                    alloc::format!("{:?}", digits)
                );
                assert_eq!((&clone).into_iter().count(), digits.len());
            }
        }
    }

    #[test]
    #[should_panic(expected = "capacity overflow")]
    fn reserving_too_much_panics_like_vec() {
        let mut digits = Digits::from_slice_with_spare(&[1, 2], 0);
        digits.reserve(usize::MAX - 2);
    }

    #[test]
    fn spilling_allocated_digits_changes_nothing() {
        let mut digits = Digits::on_heap(Vec::with_capacity(7), true);
        digits.extend_from_slice(&[1, 2, 3]);
        let capacity = digits.capacity();
        assert!(digits.spill(100, true).is_ok());
        assert!(digits.spill(100, false).is_ok());
        assert!(!is_inline(&digits));
        assert!(digits.neg());
        assert_eq!(digits[..], [1, 2, 3]);
        assert_eq!(digits.capacity(), capacity);
    }
}
