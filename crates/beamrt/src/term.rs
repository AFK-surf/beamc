//! 64-bit tagged `Eterm` runtime representation matching `beamc_core::abi`.

use beamc_core::abi;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct Eterm(pub u64);

impl Eterm {
    pub const NIL: Self = Self(abi::TERM_NIL);
    pub const THE_NON_VALUE: Self = Self(abi::TERM_THE_NON_VALUE);

    #[inline]
    pub const fn from_small(val: i64) -> Option<Self> {
        match abi::encode_small(val) {
            Some(bits) => Some(Self(bits)),
            None => None,
        }
    }

    #[inline]
    pub const fn is_small(self) -> bool {
        (self.0 & abi::TAG_SMALL_MASK) == abi::TAG_SMALL
    }

    #[inline]
    pub const fn as_small(self) -> Option<i64> {
        if self.is_small() {
            Some((self.0 as i64) >> abi::SMALL_SHIFT)
        } else {
            None
        }
    }

    #[inline]
    pub const fn from_atom(atom_id: u32) -> Self {
        Self(abi::encode_atom(atom_id))
    }

    #[inline]
    pub const fn is_atom(self) -> bool {
        (self.0 & abi::TAG_IMMED2_MASK) == abi::TAG_ATOM
    }

    #[inline]
    pub const fn is_nil(self) -> bool {
        self.0 == abi::TERM_NIL
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_int_roundtrip() {
        for v in [0i64, 1, -1, 42, -42, (1 << 58) - 1, -(1 << 58)] {
            let t = Eterm::from_small(v).expect("fits in 60-bit fixnum");
            assert!(t.is_small());
            assert_eq!(t.as_small(), Some(v));
        }
    }
}
