use crate::Arbi;

/// `false` is `0` and `true` is `1`, as for primitive integer types.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// assert_eq!(Arbi::from(false), 0);
/// assert_eq!(Arbi::from(true), 1);
/// ```
impl From<bool> for Arbi {
    #[inline]
    fn from(value: bool) -> Self {
        if value {
            Arbi::ONE
        } else {
            Arbi::ZERO
        }
    }
}

/// See [`impl From<bool> for Arbi`](#impl-From<bool>-for-Arbi).
impl From<&bool> for Arbi {
    #[inline]
    fn from(value: &bool) -> Self {
        Arbi::from(*value)
    }
}

#[cfg(test)]
mod tests {
    use crate::Arbi;

    #[test]
    fn from_bool() {
        assert_eq!(Arbi::from(false), Arbi::ZERO);
        assert_eq!(Arbi::from(true), Arbi::ONE);
        assert_eq!(Arbi::from(&false), 0);
        assert_eq!(Arbi::from(&true), 1);
        let from_into: Arbi = true.into();
        assert_eq!(from_into, 1);
    }
}
