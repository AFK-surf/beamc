//! Terms from one scope to another. They go as their external format, encoded in the scope they
//! leave and decoded in the one they enter: an atom arrives as the receiver's atom of that name,
//! and nothing of the sender's memory is left in the copy. Pids and references arrive as they
//! were (whoever has one was given it); funs, ports and handles of the runtime's own objects
//! stay where they are.

use crate::dist::etf::{Decoder, EncodeState, EtfError};
use crate::binary::borrow_binary;
use crate::heap::{copy_words, make_binary_from_vec, OwnedTerm};
use crate::nif::heap::TermHeap;
use crate::term::Eterm;
use std::borrow::Cow;

/// Why a term did not leave its scope.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Refused {
    /// It has a part that stays.
    Term,
    /// It is larger than what the sender may still hold, or than a report may be.
    Memory,
}

/// A term on its way.
pub(crate) struct Packed {
    bytes: Cow<'static, [u8]>,
    /// Only the atoms the receiver knows arrive.
    known_atoms: bool,
}

/// Encoder steps between two looks at the size of the result.
const STEPS: usize = 256;
/// Bytes they make at most.
const STEP_BYTES: usize = STEPS << 10;

impl Packed {
    /// Encodes `term` of the current scope. As a report, which has a size limit, it has text in
    /// place of what cannot leave.
    pub(crate) fn new(term: Eterm, report: Option<usize>) -> Result<Self, Refused> {
        let scope = super::current();
        let room = scope.room().min(report.unwrap_or(usize::MAX));
        // The copy may take more memory than its encoding. (It is not made here.)
        if room != usize::MAX && copy_words(term, usize::MAX).is_none_or(|words| words > room / size_of::<u64>()) {
            return Err(Refused::Memory);
        }
        let mut bytes = Vec::new();
        let mut encoder = EncodeState::crossing(term.0, report.is_some());
        loop {
            if bytes.len() > STEP_BYTES && !super::grow(&mut bytes, STEP_BYTES) {
                return Err(Refused::Memory);
            }
            let (_, done) = encoder.run::<true>(STEPS, &mut bytes).map_err(|_| Refused::Term)?;
            if bytes.len() > report.unwrap_or(usize::MAX) {
                return Err(Refused::Memory);
            }
            // Of a scope that ends, or has no room any more, what is complete is still told.
            if done {
                return Ok(Self { bytes: bytes.into(), known_atoms: scope.island.is_some() });
            }
            if bytes.len() > room || scope.is_ending() {
                return Err(Refused::Memory);
            }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.bytes.len()
    }

    /// A binary of the current scope, which the term is from, to keep it in until it goes.
    pub(crate) fn into_binary(self) -> OwnedTerm {
        OwnedTerm::build(|frag| make_binary_from_vec(frag, self.bytes.into_owned()))
    }

    /// What [`Self::into_binary`] keeps in `kept`, while that is there.
    pub(crate) fn kept(kept: &OwnedTerm) -> Option<Self> {
        Some(Self { bytes: borrow_binary(kept.term)?, known_atoms: super::current().island.is_some() })
    }

    /// The term, made in the current scope.
    pub(crate) fn unpack(&self) -> Result<OwnedTerm, EtfError> {
        let mut result = Ok(Eterm::NIL);
        let term = OwnedTerm::build(|frag| {
            let mut heap = TermHeap::from_alloc(frag);
            let mut decoder = Decoder::new(&self.bytes, &mut heap);
            decoder.safe = self.known_atoms;
            result = decoder.term(0).map(Eterm);
            result.as_ref().copied().unwrap_or(Eterm::NIL)
        });
        result.map(|_| term)
    }
}
