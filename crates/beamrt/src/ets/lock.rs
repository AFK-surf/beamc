//! The reader-writer lock of an ETS table store (one per hash shard, or the ordered tree).
//!
//! * Without `read_concurrency` it is a plain `RwLock`.
//! * With `read_concurrency` readers are *distributed* (as ERTS's frequent-read rwlocks):
//!   a reader announces itself in its thread's own cache-line-padded slot and proceeds
//!   unless a writer is active, so concurrent readers on different schedulers never
//!   write a shared cache line. A writer takes the inner lock (excluding other writers and
//!   slow-path readers), raises `writing` and waits for the slots to drain, so writes
//!   get more expensive -- the OTP trade-off the option asks for.
//!
//! A closed lock (its table was deleted) empties its data whenever a writer releases it,
//! so a write racing the deletion never leaves objects behind in the dead table.

use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{RwLock, RwLockReadGuard, RwLockWriteGuard};

/// Data that a deleted table's lock can empty.
pub trait Clear {
    fn clear_all(&mut self);
}

#[repr(align(64))]
struct Slot(AtomicUsize);

/// Reader slots per distributed lock (threads share slots modulo this).
const SLOTS: usize = 16;

/// Bytes a lock takes besides itself.
pub(super) fn reader_bytes(read_concurrency: bool) -> usize {
    if read_concurrency { SLOTS * size_of::<Slot>() } else { 0 }
}

fn my_slot() -> usize {
    thread_local! {
        static SLOT: usize = {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            NEXT.fetch_add(1, Ordering::Relaxed) % SLOTS
        };
    }
    SLOT.try_with(|s| *s).unwrap_or(0)
}

pub struct TableLock<T> {
    lock: RwLock<()>,
    data: UnsafeCell<T>,
    /// Distributed reader slots (`read_concurrency`).
    readers: Option<Box<[Slot; SLOTS]>>,
    writing: AtomicBool,
    closed: AtomicBool,
}

// SAFETY: `data` is only reached through the guards below, which uphold reader-writer
// exclusion (see the module documentation).
unsafe impl<T: Send> Send for TableLock<T> {}
unsafe impl<T: Send + Sync> Sync for TableLock<T> {}

/// The lock is never poisoned: this mirrors `std::sync::PoisonError::into_inner` so call
/// sites read like those of a `RwLock` whose poisoning is ignored.
pub struct Unpoisoned<G>(G);

impl<G> Unpoisoned<G> {
    pub fn into_inner(self) -> G {
        self.0
    }
}

pub struct ReadGuard<'a, T> {
    lock: &'a TableLock<T>,
    how: Held<'a>,
}

enum Held<'a> {
    Slot(usize),
    Inner(#[allow(dead_code)] RwLockReadGuard<'a, ()>),
}

pub struct WriteGuard<'a, T: Clear> {
    lock: &'a TableLock<T>,
    _inner: RwLockWriteGuard<'a, ()>,
}

impl<T: Clear> TableLock<T> {
    pub fn new(data: T, read_concurrency: bool) -> Self {
        TableLock {
            lock: RwLock::new(()),
            data: UnsafeCell::new(data),
            readers: read_concurrency
                .then(|| Box::new(core::array::from_fn(|_| Slot(AtomicUsize::new(0))))),
            writing: AtomicBool::new(false),
            closed: AtomicBool::new(false),
        }
    }

    pub fn read(&self) -> Result<ReadGuard<'_, T>, Unpoisoned<ReadGuard<'_, T>>> {
        if let Some(slots) = &self.readers {
            let slot = my_slot();
            // Dekker with `write`: announce, then look for a writer (both SeqCst).
            slots[slot].0.fetch_add(1, Ordering::SeqCst);
            if !self.writing.load(Ordering::SeqCst) {
                return Ok(ReadGuard {
                    lock: self,
                    how: Held::Slot(slot),
                });
            }
            slots[slot].0.fetch_sub(1, Ordering::Release);
        }
        let inner = self.lock.read().unwrap_or_else(|e| e.into_inner());
        Ok(ReadGuard {
            lock: self,
            how: Held::Inner(inner),
        })
    }

    pub fn write(&self) -> Result<WriteGuard<'_, T>, Unpoisoned<WriteGuard<'_, T>>> {
        let inner = self.lock.write().unwrap_or_else(|e| e.into_inner());
        if let Some(slots) = &self.readers {
            self.writing.store(true, Ordering::SeqCst);
            for slot in slots.iter() {
                #[cfg(target_arch = "wasm32")]
                assert_eq!(
                    slot.0.load(Ordering::SeqCst),
                    0,
                    "ETS reader crossed a Wasm scheduler boundary"
                );
                #[cfg(not(target_arch = "wasm32"))]
                {
                    let mut spins = 0u32;
                    while slot.0.load(Ordering::SeqCst) != 0 {
                        if spins < 64 {
                            core::hint::spin_loop();
                            spins += 1;
                        } else {
                            crate::sys::thread::yield_now();
                        }
                    }
                }
            }
        }
        Ok(WriteGuard {
            lock: self,
            _inner: inner,
        })
    }

    /// Closes the lock and detaches its contents under the exclusive guard.
    /// Destruction can continue outside the lock.
    pub fn close_take(&self, empty: T) -> T {
        let mut guard = self.write().unwrap_or_else(|e| e.into_inner());
        self.closed.store(true, Ordering::Relaxed);
        core::mem::replace(&mut *guard, empty)
    }

    #[cfg(test)]
    fn close(&self)
    where
        T: Default,
    {
        drop(self.close_take(T::default()));
    }
}

impl<T> core::ops::Deref for ReadGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: a reader is registered, so no writer is inside.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T> Drop for ReadGuard<'_, T> {
    fn drop(&mut self) {
        if let (Held::Slot(slot), Some(slots)) = (&self.how, &self.lock.readers) {
            slots[*slot].0.fetch_sub(1, Ordering::Release);
        }
    }
}

impl<T: Clear> core::ops::Deref for WriteGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: the writer is exclusive.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: Clear> core::ops::DerefMut for WriteGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: the writer is exclusive.
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<T: Clear> Drop for WriteGuard<'_, T> {
    fn drop(&mut self) {
        if self.lock.closed.load(Ordering::Relaxed) {
            // SAFETY: still exclusive (the inner write guard drops after this).
            unsafe { (*self.lock.data.get()).clear_all() };
        }
        if self.lock.readers.is_some() {
            self.lock.writing.store(false, Ordering::Release);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(target_arch = "wasm32"))]
    use std::sync::Arc;

    impl Clear for Vec<u64> {
        fn clear_all(&mut self) {
            self.clear();
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn distributed_readers_exclude_writers() {
        // Writers keep the two cells equal; readers must never see them differ.
        for rc in [false, true] {
            let lock = Arc::new(TableLock::new(vec![0u64, 0], rc));
            let stop = Arc::new(AtomicBool::new(false));
            let readers: Vec<_> = (0..4)
                .map(|_| {
                    let (lock, stop) = (lock.clone(), stop.clone());
                    std::thread::spawn(move || {
                        let mut seen = 0u64;
                        while !stop.load(Ordering::Relaxed) {
                            let g = lock.read().unwrap_or_else(|e| e.into_inner());
                            assert_eq!(g[0], g[1], "torn read (read_concurrency={rc})");
                            seen = seen.max(g[0]);
                        }
                        seen
                    })
                })
                .collect();
            for i in 1..=20_000u64 {
                let mut g = lock.write().unwrap_or_else(|e| e.into_inner());
                g[0] = i;
                core::hint::spin_loop();
                g[1] = i;
            }
            stop.store(true, Ordering::Relaxed);
            for r in readers {
                assert!(r.join().unwrap() <= 20_000);
            }
            assert_eq!(*lock.read().unwrap_or_else(|e| e.into_inner()), vec![20_000, 20_000]);
        }
    }

    #[test]
    fn a_closed_lock_drops_racing_writes() {
        let lock = TableLock::new(vec![1u64, 2, 3], true);
        lock.close();
        assert!(lock.read().unwrap_or_else(|e| e.into_inner()).is_empty());
        lock.write().unwrap_or_else(|e| e.into_inner()).push(4);
        assert!(lock.read().unwrap_or_else(|e| e.into_inner()).is_empty());
    }
}
