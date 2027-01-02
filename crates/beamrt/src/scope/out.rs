//! The bytes that a builtin makes one after the other.

use core::ops::{Deref, DerefMut};

use crate::bif::Exc;
use crate::term::Refused;

/// As a `Vec`, but it asks the scope for room as it grows. Where there is none the scope ends, and what
/// is added from then on is lost.
#[derive(Default)]
pub(crate) struct Out {
    bytes: Vec<u8>,
    cut: bool,
}

impl From<Vec<u8>> for Out {
    fn from(bytes: Vec<u8>) -> Self {
        Self { bytes, cut: false }
    }
}

impl Deref for Out {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

impl DerefMut for Out {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}

impl Out {
    /// All that was added, if nothing of it is lost.
    pub(crate) fn into_vec(self) -> Result<Vec<u8>, Refused> {
        if self.cut { Err(Refused) } else { Ok(self.bytes) }
    }

    pub(crate) fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    /// Makes room for `more` bytes; whether there is.
    #[inline]
    pub(crate) fn grow(&mut self, more: usize) -> bool {
        more <= self.bytes.capacity().wrapping_sub(self.bytes.len()) || self.grow_now(more)
    }

    #[cold]
    #[inline(never)]
    fn grow_now(&mut self, more: usize) -> bool {
        self.cut = self.cut || !super::grow(&mut self.bytes, more);
        !self.cut
    }

    /// Makes room for `more` bytes and no others.
    pub(crate) fn grow_exact(&mut self, more: usize) -> Result<(), Exc> {
        self.cut = self.cut || !(super::has_room(more) && self.bytes.try_reserve_exact(more).is_ok());
        if self.cut { Err(Exc::system_limit()) } else { Ok(()) }
    }

    #[inline]
    pub(crate) fn push(&mut self, byte: u8) {
        self.extend_from_slice(&[byte]);
    }

    #[inline]
    pub(crate) fn extend_from_slice(&mut self, more: &[u8]) {
        if self.grow(more.len()) {
            let len = self.bytes.len();
            // SAFETY: there is room for them, and they are not in `bytes`, which is borrowed mutably.
            unsafe {
                core::ptr::copy_nonoverlapping(more.as_ptr(), self.bytes.as_mut_ptr().add(len), more.len());
                self.bytes.set_len(len + more.len());
            }
        }
    }

    /// [`Self::extend_from_slice`] for bytes that are made only now.
    pub(crate) fn extend(&mut self, more: impl ExactSizeIterator<Item = u8>) {
        if self.grow(more.len()) {
            self.bytes.extend(more);
        }
    }
}
