//! Terms from one scope to another. They go as their external format, encoded in the scope they
//! leave and decoded in the one they enter: an atom arrives as the receiver's atom of that name,
//! and nothing of the sender's memory is left in the copy. Pids and references arrive as they
//! were (whoever has one was given it); funs, ports and handles of the runtime's own objects
//! stay where they are.

use crate::dist::etf::{DecodeState, Decoder, EtfError, ScopeBytes, ScopeEncode};
use crate::heap::{copy::{CopyStep, TermCopy}, FragmentCleanup, HeapFrag, OwnedTerm};
use crate::nif::heap::TermHeap;
use crate::term::Eterm;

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
    bytes: ScopeBytes,
    /// Only the atoms the receiver knows arrive.
    known_atoms: bool,
}

/// Encoder steps between two looks at the size of the result.
const STEPS: usize = 256;

pub(crate) struct Packing {
    count: Option<Box<TermCopy>>,
    counted: bool,
    encoder: ScopeEncode,
    room: usize,
    report: Option<usize>,
    known_atoms: bool,
}

impl Packing {
    /// # Safety
    /// The caller keeps `term` live and unmoved and resumes in its own scope.
    pub(crate) unsafe fn new(term: Eterm, report: Option<usize>) -> Self {
        let scope = super::current();
        let room = scope.room().min(report.unwrap_or(usize::MAX));
        // The copy may take more memory than its encoding.
        let count = (room != usize::MAX).then(|| Box::new(unsafe {
            TermCopy::for_count(term, room / size_of::<u64>())
        }));
        Self {
            count,
            counted: false,
            encoder: ScopeEncode::new(term, report),
            room,
            report,
            known_atoms: scope.island.is_some(),
        }
    }

    pub(crate) fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        if let Some(count) = &mut self.count {
            if !count.abort_step(budget, bytes_per_work) {
                return false;
            }
            self.count = None;
        }
        self.encoder.discard_step(budget, bytes_per_work)
    }

    pub(crate) fn step(&mut self, budget: &mut usize) -> Result<Option<Packed>, Refused> {
        if let Some(count) = &mut self.count {
            if !self.counted {
                match count.count(budget) {
                    CopyStep::Pending => return Ok(None),
                    CopyStep::Refused => return Err(Refused::Memory),
                    CopyStep::Ready => self.counted = true,
                }
            }
            if !count.abort_step(budget, crate::bulk::COPY_BYTES_PER_RED) {
                return Ok(None);
            }
            self.count = None;
        }
        if *budget == 0 {
            return Ok(None);
        }
        let offered = (*budget).min(STEPS);
        let mut left = offered;
        let output = self.encoder.step(&mut left);
        *budget -= offered - left;
        let output = output.map_err(|error| match error {
            EtfError::SystemLimit => Refused::Memory,
            _ => Refused::Term,
        })?;
        let len = output.as_ref().map_or_else(|| self.encoder.len(), |bytes| bytes.as_slice().len());
        if len > self.report.unwrap_or(usize::MAX)
            || (output.is_none() && (len > self.room || super::current().is_ending()))
        {
            return Err(Refused::Memory);
        }
        Ok(output.map(|bytes| Packed { bytes, known_atoms: self.known_atoms }))
    }
}

#[derive(Default)]
pub(crate) struct Unpacking {
    state: DecodeState,
    pos: usize,
    work_due: usize,
    ready: Option<Eterm>,
    pub(crate) frag: HeapFrag,
}

// SAFETY: decoder cursors point only into the private, nonmoving fragment. Each
// turn operates exclusively on this state in the scope that owns the fragment.
unsafe impl Send for Unpacking {}

impl Unpacking {
    /// Goes on in the receiving scope. The cursor keeps the part already decoded in `frag`.
    pub(crate) fn step(&mut self, packed: &Packed, budget: &mut usize) -> Result<Option<Eterm>, EtfError> {
        self.work_due = crate::bulk::debit_work(budget, self.work_due);
        if *budget == 0 {
            return Ok(None);
        }
        if self.ready.is_some() {
            return Ok(self.ready.take());
        }
        let mut heap = TermHeap::from_alloc(&mut self.frag);
        let mut decoder = Decoder::for_scope(packed.bytes.as_slice(), &mut heap, packed.known_atoms);
        decoder.pos = self.pos;
        let (used, done) = decoder.term_step(0, &mut self.state, (*budget).min(STEPS))?;
        self.pos = decoder.pos;
        self.work_due = crate::bulk::debit_work(budget, used);
        let done = done.map(Eterm);
        if self.work_due == 0 {
            return Ok(done);
        }
        self.ready = done;
        Ok(None)
    }
}

/// The copy of a report that has no loan. Its destination pays for the decoded
/// term and the encoding stays in the scope that made it.
pub(super) struct ReportCopy {
    packing: Option<Packing>,
    packed: Option<Packed>,
    decoder: Option<Unpacking>,
    ready: Option<OwnedTerm>,
    cleanup: Option<FragmentCleanup>,
    refusal: Option<Refused>,
}

impl ReportCopy {
    /// # Safety
    /// The caller keeps the term live and unmoved until the report is finished.
    pub(super) unsafe fn new(term: Eterm, limit: Option<usize>) -> Self {
        Self {
            // SAFETY: the caller holds the term.
            packing: Some(unsafe { Packing::new(term, limit) }),
            packed: None,
            decoder: None,
            ready: None,
            cleanup: None,
            refusal: None,
        }
    }

    pub(super) fn step(
        &mut self, to: super::ScopeRef, budget: &mut usize, bytes_per_work: usize,
    ) -> Result<Option<OwnedTerm>, Refused> {
        if self.refusal.is_none() {
            match self.advance(to, budget, bytes_per_work) {
                Ok(result) => return Ok(result),
                Err(error) => self.refusal = Some(error),
            }
        }
        if self.abort_step(to, budget, bytes_per_work) {
            return Err(self.refusal.take().expect("the report was refused"));
        }
        Ok(None)
    }

    fn advance(
        &mut self, to: super::ScopeRef, budget: &mut usize, bytes_per_work: usize,
    ) -> Result<Option<OwnedTerm>, Refused> {
        if let Some(packing) = &mut self.packing {
            let Some(packed) = packing.step(budget)? else { return Ok(None) };
            self.packed = Some(packed);
            self.packing = None;
        }
        if *budget == 0 {
            return Ok(None);
        }
        if self.ready.is_none() {
            let _in = super::enter(to);
            let decoder = self.decoder.get_or_insert_with(Unpacking::default);
            let packed = self.packed.as_ref().expect("encoding is ready");
            let decoded = decoder.step(packed, budget).map_err(|_| Refused::Term)?;
            let Some(term) = decoded else { return Ok(None) };
            self.ready = Some(OwnedTerm { term, frag: self.decoder.take().unwrap().frag });
        }
        if !release_encoding(&mut self.packed, budget, bytes_per_work) {
            return Ok(None);
        }
        Ok(self.ready.take())
    }

    pub(super) fn discard(&mut self, term: OwnedTerm) {
        self.cleanup = Some(FragmentCleanup::new(term.frag));
    }

    pub(super) fn abort_step(
        &mut self, to: super::ScopeRef, budget: &mut usize, bytes_per_work: usize,
    ) -> bool {
        if let Some(packing) = &mut self.packing {
            if !packing.abort_step(budget, bytes_per_work) {
                return false;
            }
            self.packing = None;
        }
        if !release_encoding(&mut self.packed, budget, bytes_per_work) {
            return false;
        }
        if self.decoder.is_some() || self.ready.is_some() || self.cleanup.is_some() {
            let _in = super::enter(to);
            if let Some(ready) = self.ready.take() {
                self.discard(ready);
            }
            if let Some(decoder) = self.decoder.take() {
                self.cleanup = Some(FragmentCleanup::new(decoder.frag));
            }
            if let Some(cleanup) = &mut self.cleanup {
                if !cleanup.run(budget, bytes_per_work) {
                    return false;
                }
                self.cleanup = None;
            }
        }
        true
    }
}

/// Releases an encoding in the scope that produced it, once it has no readers.
pub(super) fn release_encoding(packed: &mut Option<Packed>, budget: &mut usize, bytes_per_work: usize) -> bool {
    if let Some(data) = packed {
        if !data.bytes.discard_step(budget, bytes_per_work) {
            return false;
        }
        *packed = None;
    }
    true
}

impl Packed {
    /// Encodes `term` of the current scope. As a report, which has a size limit, it has text in
    /// place of what cannot leave.
    pub(crate) fn new(term: Eterm, report: Option<usize>) -> Result<Self, Refused> {
        // SAFETY: the whole operation runs before leaving the caller's turn.
        let mut packing = unsafe { Packing::new(term, report) };
        loop {
            let mut budget = STEPS;
            if let Some(packed) = packing.step(&mut budget)? {
                return Ok(packed);
            }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.bytes.as_slice().len()
    }

    /// The term, made in the current scope.
    pub(crate) fn unpack(&self) -> Result<OwnedTerm, EtfError> {
        let mut decoding = Unpacking::default();
        loop {
            let mut budget = STEPS;
            if let Some(term) = decoding.step(self, &mut budget)? {
                return Ok(OwnedTerm { term, frag: decoding.frag });
            }
        }
    }
}
