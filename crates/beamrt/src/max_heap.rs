use crate::bif::{BifResult, Exc};
use crate::heap::OwnedTerm;
use crate::process::Process;
use crate::{Eterm, map};
use std::sync::atomic::{AtomicU64, Ordering};

const SIZE_MASK: u64 = (1u64 << 59) - 1;
pub(crate) const KILL: u64 = 1 << 60;
const ERROR_LOGGER: u64 = 1 << 61;
const SHARED_BINARIES: u64 = 1 << 62;
// This is a per-process collection limit in words. It leaves room for the
// GC copy space while leaving headroom under the 128 MiB linker cap.
const DEFAULT_WORDS: u64 = if cfg!(target_arch = "wasm32") {
    8 << 20
} else {
    0
};
static DEFAULT: AtomicU64 = AtomicU64::new(KILL | ERROR_LOGGER | DEFAULT_WORDS);

#[derive(Debug, Clone, Copy)]
pub(crate) struct MaxHeap(u64);

impl MaxHeap {
    pub(crate) fn current_default() -> Self {
        Self(DEFAULT.load(Ordering::Acquire))
    }

    pub(crate) fn parse_opt(value: Eterm) -> Result<Self, Exc> {
        Self::current_default().parse(value)
    }

    pub(crate) fn raw(self) -> u64 {
        self.0
    }

    pub(crate) fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    pub(crate) fn size(self) -> usize {
        // A cap above the entire address space cannot constrain an allocation.
        usize::try_from(self.0 & SIZE_MASK).unwrap_or(usize::MAX)
    }

    pub(crate) fn as_map<A: crate::heap::TermAlloc + ?Sized>(self, p: &mut A) -> Eterm {
        map::from_pairs(
            p,
            &[
                (crate::atom!("size"), Eterm::small((self.0 & SIZE_MASK) as i64)),
                (crate::atom!("kill"), Eterm::from_bool(self.0 & KILL != 0)),
                (
                    crate::atom!("error_logger"),
                    Eterm::from_bool(self.0 & ERROR_LOGGER != 0),
                ),
                (
                    crate::atom!("include_shared_binaries"),
                    Eterm::from_bool(self.0 & SHARED_BINARIES != 0),
                ),
            ],
        )
    }

    fn parse(self, value: Eterm) -> Result<Self, Exc> {
        let size = if value.is_map() {
            map::get(value, crate::atom!("size")).ok_or_else(Exc::badarg)?
        } else {
            value
        };
        let size = size
            .as_small()
            .filter(|&n| n >= 0 && n as u64 <= SIZE_MASK)
            .ok_or_else(Exc::badarg)? as u64;
        let mut next = (self.0 & !SIZE_MASK) | size;
        if value.is_map() {
            for (key, flag) in [
                (crate::atom!("kill"), KILL),
                (crate::atom!("error_logger"), ERROR_LOGGER),
                (crate::atom!("include_shared_binaries"), SHARED_BINARIES),
            ] {
                match map::get(value, key) {
                    Some(Eterm::TRUE) => next |= flag,
                    Some(Eterm::FALSE) => next &= !flag,
                    Some(_) => return Err(Exc::badarg()),
                    None => {}
                }
            }
        }
        Ok(Self(next))
    }

    /// Words currently accounted against `max_heap_size` before adding new GC spaces.
    pub(crate) fn base_words(self, p: &Process) -> usize {
        let mut words = p.heap_words();
        for fragment in &p.heap.survivors {
            words = words.saturating_add(fragment.used_words());
        }
        let sp = p.ctx.saved_sp();
        #[cfg(not(target_arch = "wasm32"))]
        if (p.stack_lo()..p.stack_hi()).contains(&sp) {
            words = words.saturating_add((p.stack_hi() - sp) / 8);
        }
        #[cfg(target_arch = "wasm32")]
        if let Some(stack) = &p.stack {
            words = words.saturating_add(stack.live_bytes(sp) / 8);
        }
        if self.0 & SHARED_BINARIES != 0 {
            words = words.saturating_add(p.heap.binary_words());
        }
        words
    }

    /// Accounts for the old spaces and the new space that will coexist during GC.
    #[cold]
    pub(crate) fn allow_collection(self, p: &mut Process, new_words: usize) -> bool {
        let words = self.base_words(p).saturating_add(new_words);
        if words <= self.size() {
            return true;
        }
        if self.0 & ERROR_LOGGER != 0 {
            crate::system_logger::max_heap_reached(p, self.size(), words, self.0 & KILL != 0);
        }
        if self.0 & KILL == 0 {
            return true;
        }
        // No collection runs now, yet a minor pass of an earlier retry round may have left
        // old-to-young edges: any collection before the process exits must be a fullsweep.
        p.heap.minor_since_major = p.heap.fullsweep_after;
        if p.pending_exit.is_none() {
            p.pending_exit =
                crate::process::PendingExit::Some(OwnedTerm::immediate(crate::atom!("killed")));
        }
        false
    }
}

pub(crate) fn process_flag(p: &mut Process, value: Eterm) -> BifResult {
    let next = MaxHeap::current_default().parse(value)?;
    if next.size() != 0 && next.size() < p.heap.min_heap {
        return Err(Exc::badarg());
    }
    let previous = std::mem::replace(&mut p.max_heap, next);
    Ok(previous.as_map(p))
}

pub(crate) fn system_flag(p: &mut Process, value: Eterm) -> BifResult {
    let mut current = MaxHeap::current_default();
    loop {
        let next = current.parse(value)?;
        match DEFAULT.compare_exchange_weak(current.0, next.0, Ordering::AcqRel, Ordering::Acquire)
        {
            Ok(_) => return Ok(current.as_map(p)),
            Err(actual) => current = MaxHeap(actual),
        }
    }
}
