//! FIFO persistent-term writes. A ticket is a BIF continuation, never a lock
//! guard. The queue owns the input and the work so a synchronous native caller
//! can advance older requests even on a single scheduler.
use super::*;
use crate::bif::{self, Exc};
use std::collections::BTreeMap;

// Bound the writer critical section, including clearing slots and probing
// clusters. Four slots per reduction allows ~60 ns per slot at 4000 reds/ms.
const CHUNK: usize = 512;
const PER_RED: usize = 4;

#[derive(Clone, Copy)]
pub(crate) enum Op {
    Put,
    New,
    Erase,
    Clear,
}

struct Request {
    pid: Option<u64>,
    result: Arc<OnceLock<bool>>,
    op: Op,
    input: Arc<PersistentSlab>,
}

#[derive(Default)]
pub(super) struct Writers {
    serial: u64,
    queue: BTreeMap<u64, Request>,
    build: Option<Build>,
    // At most one previous epoch outstanding. Never reuse its parity
    // until its last reader is gone and the snapshot has been released.
    cleanup: Option<Cleanup>,
}

struct Build {
    next: Snapshot,
    skip: Option<Arc<PersistentSlab>>,
    cursor: usize,
    insert: Option<SnapshotEntry>,
    probing: Option<(SnapshotEntry, usize)>,
}

impl Build {
    fn start(cur: &Snapshot, req: &Request) -> Result<Self, bool> {
        let mut build = Self {
            next: Snapshot { seed: cur.seed, len: 0, slots: Vec::new() },
            skip: None, cursor: 0, insert: None, probing: None,
        };
        if matches!(req.op, Op::Clear) {
            if cur.is_empty() { return Err(false); }
            build.next = empty_snapshot();
            return Ok(build);
        }
        let old = cur.find(req.input.key);
        let len = if matches!(req.op, Op::Erase) {
            if old.is_none() { return Err(false); }
            cur.len - 1
        } else {
            if let Some(entry) = old {
                if term::eq_exact(entry.value, req.input.value) { return Err(true); }
                if matches!(req.op, Op::New) { return Err(false); }
            }
            let hash = term::hash_term(req.input.key, cur.seed);
            build.insert = Some(SnapshotEntry::new(hash, Arc::clone(&req.input)));
            cur.len + usize::from(old.is_none())
        };
        if !Snapshot::fits(len) { return Err(false); }
        build.skip = old.map(|e| Arc::clone(&e.slab));
        build.next.len = len;
        if len != 0 {
            build.next.slots = Vec::with_capacity(Snapshot::capacity(len));
        }
        Ok(build)
    }

    fn step(&mut self, cur: &Snapshot, left: &mut usize) -> bool {
        if self.next.len == 0 { return true; }
        let cap = Snapshot::capacity(self.next.len);
        let slots = &mut self.next.slots;
        let init = (*left).min(cap - slots.len());
        // With unchanged capacity, a put preserves every probe chain.
        // Copy the slots in place and probe only the key being written.
        // Erase must close holes, and a resize changes the hash mask.
        if self.next.len >= cur.len && cap == cur.slots.len() {
            let start = slots.len();
            slots.extend_from_slice(&cur.slots[start..start + init]);
            self.cursor = cap;
        } else {
            slots.resize_with(slots.len() + init, || None);
        }
        *left -= init;
        while *left > 0 {
            *left -= 1;
            let (entry, i) = if let Some(probe) = self.probing.take() {
                probe
            } else {
                let entry = if let Some(slot) = cur.slots.get(self.cursor) {
                    self.cursor += 1;
                    let Some(entry) = slot else { continue };
                    if self.skip.as_ref().is_some_and(|s| Arc::ptr_eq(s, &entry.slab)) {
                        continue;
                    }
                    entry.clone()
                } else if let Some(entry) = self.insert.take() {
                    entry
                } else {
                    return true;
                };
                let start = entry.hash as usize & (cap - 1);
                (entry, start)
            };
            if slots[i].as_ref().is_some_and(|e| {
                self.skip.as_ref().is_none_or(|s| !Arc::ptr_eq(s, &e.slab))
            }) {
                self.probing = Some((entry, (i + 1) & (cap - 1)));
            } else {
                scope::crowd(i.wrapping_sub(entry.hash as usize) & (cap - 1));
                slots[i] = Some(entry);
            }
        }
        false
    }
}

// Keep the allocation as a raw pointer until grace: constructing a Box
// would assert exclusivity while an old reader may still have a reference.
struct Cleanup {
    owner: u64,
    old: AtomicPtr<Snapshot>,
    parity: Option<usize>,
    removed: Option<Arc<PersistentSlab>>,
    clear: bool,
    sweep: bool,
}

impl Drop for Cleanup {
    fn drop(&mut self) {
        // SAFETY: a completed cleanup, a private abandoned build, or
        // destruction of the whole store when no readers remain.
        drop(unsafe { Box::from_raw(*self.old.get_mut()) });
    }
}

impl Writers {
    // Between the pointer swap and retire(), borrowed slabs are still in
    // the old allocation. Readers of the provenance list must see those too.
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(super) fn unpublished_retirements(&self) -> impl Iterator<Item = &PersistentSlab> {
        self.cleanup.iter().flat_map(|cleanup| {
            // SAFETY: the writer lock prevents cleanup from advancing.
            let old = unsafe { &*cleanup.old.load(Ordering::Relaxed) };
            cleanup.removed.iter().map(Arc::as_ref).chain(
                cleanup.clear.then_some(old).into_iter().flat_map(Snapshot::entries).map(|e| e.slab.as_ref())
            )
        })
    }

    fn drain(&mut self, store: &Store, terms: &Terms, left: &mut usize, effects: &mut Effects) -> bool {
        let Some(cleanup) = &mut self.cleanup else { return true };
        if let Some(parity) = cleanup.parity {
            if store.readers[parity].iter().any(|c| c.0.load(Ordering::SeqCst) != 0) {
                return false;
            }
            cleanup.parity = None;
        }
        // SAFETY: no reader can use the old snapshot after this grace
        // period. The queue mutex excludes concurrent writers and inspectors.
        let old = unsafe { &mut **cleanup.old.get_mut() };
        let mut slabs = Vec::new();
        let n = old.slots.len().min(*left);
        *left -= n;
        let keep = old.slots.len() - n;
        if cleanup.clear {
            slabs.extend(old.slots.drain(keep..).flatten().map(|e| e.slab));
        } else if cleanup.owner == 0 {
            // A cancelled build can contain an unpublished resource.
            effects.release.extend(old.slots.drain(keep..).flatten().map(|e| e.slab));
        } else {
            // The only slab the new snapshot does not hold has a separate
            // strong reference in removed. No per-slot identity check.
            old.slots.truncate(keep);
            if keep == 0 { slabs.extend(cleanup.removed.take()); }
        }
        // Unchanged slabs are still owned by the published snapshot.
        // Removed slabs can run resource destructors, always outside the lock.
        cleanup.sweep |= retire(terms, slabs.extract_if(.., |s| s.shares_storage()).collect());
        effects.release.extend(slabs);
        if old.slots.is_empty() {
            // A clear may retire slabs in every chunk. Walk the process
            // table once per publication, after the last such generation.
            effects.sweep = cleanup.sweep;
            self.cleanup = None;
        }
        true
    }

    fn advance(&mut self, store: &Store, terms: &Terms, left: &mut usize, effects: &mut Effects) -> bool {
        let id = *self.queue.first_key_value().unwrap().0;
        if let Some(cleanup) = &self.cleanup {
            let own = cleanup.owner == id;
            if !self.drain(store, terms, left, effects) { return false; }
            if own && self.cleanup.is_none() {
                self.finish(id, true, effects);
            }
            return true;
        }
        let first = &self.queue[&id];
        // SAFETY: the writer mutex protects the current owning pointer.
        let cur = unsafe { &*store.ptr.load(Ordering::SeqCst) };
        let result = 'update: {
            if self.build.is_none() {
                match Build::start(cur, first) {
                    Err(answer) => break 'update answer,
                    Ok(build) => self.build = Some(build),
                }
            }
            if !self.build.as_mut().unwrap().step(cur, left) { return true; }
            let build = self.build.take().unwrap();
            let old = store.ptr.swap(Box::into_raw(Box::new(build.next)), Ordering::SeqCst);
            let parity = store.epoch.fetch_add(1, Ordering::SeqCst) & 1;
            self.cleanup = Some(Cleanup {
                owner: id, old: AtomicPtr::new(old), parity: Some(parity), removed: build.skip,
                clear: matches!(first.op, Op::Clear), sweep: false,
            });
            if !self.drain(store, terms, left, effects) { return false; }
            if self.cleanup.is_some() { return true; }
            true
        };
        self.finish(id, result, effects);
        true
    }

    fn finish(&mut self, id: u64, result: bool, effects: &mut Effects) {
        self.queue[&id].result.set(result).unwrap();
        effects.finished = self.queue.remove(&id);
        effects.next = self.queue.first_key_value().and_then(|(_, r)| r.pid);
    }
}

// A request can be completed by a synchronous helper. RequestComplete is
// queued before wakeup, so a wake racing with EXC_WAIT cannot be lost.
fn notify(scope: ScopeRef, pid: Option<u64>) {
    if let Some(pr) = pid.and_then(|id| scope.find(id)) {
        crate::scheduler::push_signal(&pr, crate::mailbox::Signal::RequestComplete, false);
    }
}

#[derive(Default)]
struct Effects {
    finished: Option<Request>,
    next: Option<u64>,
    sweep: bool,
    release: Vec<Arc<PersistentSlab>>,
}

impl Effects {
    fn apply(self, scope: ScopeRef, caller: Option<&mut Process>) {
        let own = caller.as_ref().map(|p| p.id);
        if let Some(finished) = self.finished {
            if finished.pid != own { notify(scope, finished.pid); }
            notify(scope, self.next);
        }
        if self.sweep {
            crate::scheduler::wake_literal_readers(scope, scope.terms.generation(), caller);
            scope.terms.request_reap();
            // Preserve synchronous destruction when no process borrowed
            // the retired resources. Never reenter writer maintenance.
            reap_retired(scope);
        }
    }
}

struct Ticket {
    scope: ScopeRef,
    id: u64,
    result: Arc<OnceLock<bool>>,
}

impl Ticket {
    fn enqueue(scope: ScopeRef, pid: Option<u64>, op: Op, key: Eterm, value: Eterm) -> Option<Self> {
        // In certified images every writer is synchronous. No suspended
        // owner can be ahead of a certified put in the FIFO.
        assert!(pid.is_none() || !crate::certified::enabled());
        let input = Arc::new(PersistentSlab::new(key, value));
        // Sizing or copying an oversized term can end a limited scope.
        // Never publish the placeholder slab or suspend a stopped process.
        if scope.is_ending() { return None; }
        let result = Arc::new(OnceLock::new());
        let mut writers = scope.terms.store().writer.lock().unwrap_or_else(|e| e.into_inner());
        writers.serial += 1;
        let id = writers.serial;
        writers.queue.insert(id, Request { pid, result: result.clone(), op, input });
        Some(Self { scope, id, result })
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        if self.result.get().is_some() { return; }
        let terms = &self.scope.terms;
        let mut writers = terms.store().writer.lock().unwrap_or_else(|e| e.into_inner());
        let front = writers.queue.first_key_value().is_some_and(|(&id, _)| id == self.id);
        let cancelled = writers.queue.remove(&self.id);
        let mut wake = None;
        let build = if front {
            wake = writers.queue.first_key_value().and_then(|(_, req)| req.pid);
            writers.build.take()
        } else { None };
        if let Some(build) = build {
            debug_assert!(writers.cleanup.is_none());
            writers.cleanup = Some(Cleanup {
                owner: 0, old: AtomicPtr::new(Box::into_raw(Box::new(build.next))),
                parity: None, removed: None, clear: false, sweep: false,
            });
        }
        if writers.cleanup.is_some() && writers.queue.is_empty() {
            terms.abandoned.store(true, Ordering::Release);
        }
        drop(writers);
        notify(self.scope, wake);
        drop(cancelled);
    }
}

// When the last writer is killed, scheduler maintenance (or the next
// writer) releases the abandoned allocation a chunk at a time.
pub(super) fn abandoned(scope: ScopeRef) {
    let terms = &scope.terms;
    let store = terms.store();
    let Ok(mut writers) = store.writer.try_lock() else { return };
    let mut effects = Effects::default();
    if writers.queue.is_empty() {
        let mut left = CHUNK;
        writers.drain(store, terms, &mut left, &mut effects);
    }
    terms.abandoned.store(writers.cleanup.is_some() && writers.queue.is_empty(), Ordering::Release);
    drop(writers);
    effects.apply(scope, None);
}

enum Progress {
    Done(bool),
    Wait,
    Yield,
    More,
}

impl Ticket {
    fn step(&self, caller: Option<&mut Process>, left: &mut usize, sync: bool) -> Progress {
        let terms = &self.scope.terms;
        let store = terms.store();
        let mut writers = store.writer.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&done) = self.result.get() { return Progress::Done(done); }
        if !sync && writers.queue.first_key_value().unwrap().0 != &self.id {
            return Progress::Wait;
        }
        let mut effects = Effects::default();
        let progress = writers.advance(store, terms, left, &mut effects);
        drop(writers);
        effects.apply(self.scope, caller);
        if let Some(&done) = self.result.get() {
            Progress::Done(done)
        } else if progress {
            Progress::More
        } else {
            Progress::Yield
        }
    }
}

pub(super) fn synchronous(
    mut caller: Option<&mut Process>, op: Op, key: Eterm, value: Eterm,
) -> bool {
    let scope = caller.as_ref().map_or_else(scope::current, |p| p.scope);
    let Some(ticket) = Ticket::enqueue(scope, None, op, key, value) else { return false };
    loop {
        let mut left = CHUNK;
        let progress = ticket.step(caller.as_deref_mut(), &mut left, true);
        if let Some(p) = caller.as_deref_mut() {
            bif::charge(p, (CHUNK - left).div_ceil(PER_RED).max(1) as i64);
        }
        match progress {
            Progress::Done(result) => {
                reap(scope);
                return result;
            }
            Progress::More => {}
            #[cfg(not(target_arch = "wasm32"))]
            Progress::Yield => crate::sys::thread::yield_now(),
            #[cfg(target_arch = "wasm32")]
            Progress::Yield => panic!("active persistent_term reader during synchronous write"),
            Progress::Wait => unreachable!(),
        }
    }
}

pub(crate) fn write(p: &mut Process, op: Op, key: Eterm, value: Eterm) -> Result<bool, Exc> {
    use bif::BIF_PTERM_WRITE;
    let ticket = match bif::take_trap::<Ticket>(p, BIF_PTERM_WRITE) {
        Some(ticket) => *ticket,
        None => {
            if matches!(op, Op::Put | Op::New) {
                bif::charge(p, (heap::size_of_term(value) / bif::ELEMS_PER_RED) as i64);
            }
            // The certified FP_WORLD row permits neither traps nor waits.
            if crate::certified::enabled() {
                let result = synchronous(Some(p), op, key, value);
                return if p.scope.is_ending() { Err(Exc::system_limit()) } else { Ok(result) };
            }
            let Some(ticket) = Ticket::enqueue(p.scope, Some(p.id), op, key, value) else {
                return Err(Exc::system_limit());
            };
            ticket
        }
    };
    loop {
        let budget = (p.ctx.reds_left.clamp(1, (CHUNK / PER_RED) as i64) as usize) * PER_RED;
        let mut left = budget;
        let progress = ticket.step(Some(p), &mut left, false);
        if p.scope.is_ending() { return Err(Exc::system_limit()); }
        bif::charge(p, (budget - left).div_ceil(PER_RED).max(1) as i64);
        match progress {
            Progress::Done(result) => return Ok(result),
            Progress::More if p.ctx.reds_left > 0 => continue,
            Progress::More | Progress::Yield => return Err(bif::set_trap(p, BIF_PTERM_WRITE, ticket)),
            Progress::Wait => {
                let mut trap = bif::set_trap(p, BIF_PTERM_WRITE, ticket);
                trap.class = bif::EXC_WAIT;
                return Err(trap);
            }
        }
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::process::Entry;
    use std::sync::Barrier;

    fn process(id: u64) -> Process {
        Process::new(id, Entry::Compiled(0), 256, crate::asm_ctx::alloc_stack(65536))
    }

    #[test]
    fn interrupted_writes_resume_or_cancel_without_publishing_a_partial_table() {
        let scope = scope::Scope::new(1);
        let scope = ScopeRef::new(&scope);
        let _entered = scope::enter(scope);
        let mut first = process(1);
        let waiter = crate::scheduler::TestProcGuard::register(2);
        // SAFETY: the test holds the running process, never scheduled.
        let second = unsafe { waiter.cell.proc_mut() };
        let key = Eterm::small(1);
        for i in 0..256 {
            put(Eterm::small(i).0, Eterm::OK.0);
        }
        first.ctx.reds_left = 1;
        assert!(write(&mut first, Op::Put, key, Eterm::TRUE).unwrap_err().is_trap());
        second.ctx.reds_left = 1;
        assert_eq!(write(second, Op::Erase, key, Eterm::NIL).unwrap_err().class, bif::EXC_WAIT);
        let store = scope.terms.store();
        assert_eq!(store.writer.lock().unwrap().build.as_ref().unwrap().next.slots.len(), PER_RED);
        assert!(waiter.cell.sh.inbound.is_empty());
        first.trap = None;
        assert!(!waiter.cell.sh.inbound.is_empty());
        assert_eq!(get(key.0).unwrap().value, Eterm::OK);
        assert_eq!(store.writer.lock().unwrap().queue.len(), 1);

        let mut chunks = 0;
        loop {
            second.ctx.reds_left = 1;
            match write(second, Op::Erase, key, Eterm::NIL) {
                Err(e) if e.is_trap() => chunks += 1,
                Ok(true) => break,
                _ => panic!("next writer lost its place"),
            }
            let n = info().0;
            assert!(n == 256 || n == 255);
            assert_eq!(get(key.0).is_some(), n == 256);
            assert!(chunks <= 2048);
        }
        assert!(chunks >= 512 / PER_RED);
        assert_eq!(info().0, 255);
        let writers = store.writer.lock().unwrap();
        assert!(writers.queue.is_empty() && writers.build.is_none() && writers.cleanup.is_none());
    }

    #[test]
    fn copying_slots_keeps_the_complete_old_snapshot_until_publication() {
        let scope = scope::Scope::new(1);
        let scope = ScopeRef::new(&scope);
        let _entered = scope::enter(scope);
        let mut p = process(1);
        for i in 0..128 { put(Eterm::small(i).0, Eterm::OK.0); }
        let key = Eterm::small(63);
        let old = Arc::downgrade(&get(key.0).unwrap());
        let mut copied = 0;
        loop {
            p.ctx.reds_left = 1;
            let step = write(&mut p, Op::Put, key, Eterm::TRUE);
            let building = scope.terms.store().writer.lock().unwrap().build.is_some();
            read(scope, |snapshot| {
                let mut count = 0;
                for e in snapshot.entries() {
                    let updated = e.key == key && !building;
                    assert_eq!(e.value, if updated { Eterm::TRUE } else { Eterm::OK });
                    count += 1;
                }
                assert_eq!(count, 128);
            });
            if building { copied += PER_RED; }
            match step {
                Ok(true) => break,
                Err(e) if e.is_trap() => (),
                _ => panic!("failed to finish the overwrite"),
            }
        }
        // Copy once plus a single target probe, even for a wrapped cluster.
        assert!((256..=256 + 128 + PER_RED).contains(&copied));
        assert!(old.upgrade().is_none());
    }

    #[test]
    fn cancelling_a_slot_copy_releases_its_references() {
        let scope = scope::Scope::new(1);
        let scope = ScopeRef::new(&scope);
        let _entered = scope::enter(scope);
        let mut p = process(1);
        for i in 0..128 { put(Eterm::small(i).0, Eterm::OK.0); }
        let key = Eterm::small(63);
        let old = Arc::downgrade(&get(key.0).unwrap());
        p.ctx.reds_left = 256 / PER_RED as i64;
        assert!(write(&mut p, Op::Put, key, Eterm::TRUE).unwrap_err().is_trap());
        let input = {
            let writers = scope.terms.store().writer.lock().unwrap();
            let build = writers.build.as_ref().unwrap();
            assert_eq!(build.next.entries().count(), 128);
            Arc::downgrade(&build.insert.as_ref().unwrap().slab)
        };
        p.trap = None;
        reap(scope);
        assert!(input.upgrade().is_none());
        assert_eq!(old.strong_count(), 1);
        assert_eq!(get(key.0).unwrap().value, Eterm::OK);
        assert!(erase(key.0));
        assert!(old.upgrade().is_none());
    }

    #[test]
    fn native_writer_advances_earlier_traps_in_fifo_order() {
        let scope = scope::Scope::new(1);
        let scope = ScopeRef::new(&scope);
        let _entered = scope::enter(scope);
        let mut first = process(1);
        let mut second = process(2);
        let key = Eterm::small(7);
        first.ctx.reds_left = 1;
        assert!(write(&mut first, Op::Put, key, Eterm::TRUE).unwrap_err().is_trap());
        assert_eq!(write(&mut second, Op::New, key, Eterm::FALSE).unwrap_err().class, bif::EXC_WAIT);
        // Neither queued process can run on this thread until erase returns.
        assert!(erase(key.0));
        assert!(write(&mut first, Op::Put, key, Eterm::TRUE).unwrap());
        assert!(!write(&mut second, Op::New, key, Eterm::FALSE).unwrap());
        assert!(get(key.0).is_none());
        first.ctx.reds_left = 1;
        assert!(write(&mut first, Op::Put, key, Eterm::TRUE).unwrap_err().is_trap());
        put(key.0, Eterm::OK.0);
        assert!(write(&mut first, Op::Put, key, Eterm::TRUE).unwrap());
        assert_eq!(get(key.0).unwrap().value, Eterm::OK);
    }

    #[test]
    fn old_epoch_delays_reclamation_without_blocking_a_scheduler() {
        let scope = scope::Scope::new(1);
        let scope = ScopeRef::new(&scope);
        let _entered = scope::enter(scope);
        let mut p = process(1);
        for i in 0..16 {
            put(Eterm::small(i).0, Eterm::OK.0);
        }
        let old = Arc::downgrade(&get(Eterm::small(1).0).unwrap());
        let barrier = Barrier::new(2);
        std::thread::scope(|threads| {
            threads.spawn(|| read(scope, |snapshot| {
                barrier.wait();
                barrier.wait();
                assert_eq!(snapshot.entries().count(), 16);
            }));
            barrier.wait();
            p.ctx.reds_left = 4000;
            let result = write(&mut p, Op::Clear, Eterm::NIL, Eterm::NIL);
            p.trap = None; // Killed after the swap, before grace.
            reap(scope);
            let held = old.upgrade().is_some();
            let count = info().0;
            barrier.wait();
            assert!(result.unwrap_err().is_trap());
            assert!(held);
            assert_eq!(count, 0);
        });
        reap(scope);
        assert!(old.upgrade().is_none());
        assert!(!scope.terms.abandoned.load(Ordering::Acquire));
    }
}
