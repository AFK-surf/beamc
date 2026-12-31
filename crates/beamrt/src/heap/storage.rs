//! What a scope with a limit keeps its small blocks and its runs of pages in: slabs and carriers
//! of its own, which it pays for. One live block keeps its whole container, so in containers that
//! scopes share, a scope could make the instance keep many times what it is charged.
//!
//! * A container is charged by the pages that were ever used in it, for as long as it is there.
//!   What lies in it is not charged: `Line::held` changes when a container grows or goes, by one
//!   step, and not for what is made and freed within.
//! * A slab or a carrier is added when none there has room. All the others of a class of slabs are
//!   then full, and of every other carrier more than half has been used at some time, and is charged
//!   until it goes (a run is less than half a carrier; those pages may be free by now). So the
//!   limit bounds the number of carriers, each a mapping: one for each half a mebibyte of it, and
//!   one more. (Slabs lie in regions of 2 MiB that all scopes share.)
//! * A block holds a reference on the account, and with it on the storage: it can be freed by
//!   anyone at any time. The storage itself has only a weak one.
//! * So the containers go with the last reference, which need not be when the scope ends: a thread
//!   outside any scope that is given a block puts it into its own pool, and the block's container
//!   stays, charged to the account, until that pool gives it up or the thread ends.
//! * The last slab of a class and the last carrier stay, empty, so that a scope which makes and
//!   drops one block does not map and unmap; they stay charged, until the scope ends ([`Storage::trim`]).
//!
//! What is made for another scope to receive ([`apart`]) goes into no container: its sender pays
//! for all of it, and all of it changes hands at once.

use super::*;
use crate::account::allocations::{shared, with_active};
use crate::account::Account;
use crate::carrier::{Carriers, PageSource, Run, CARRIER_BYTES, SINGLE_BLOCK_THRESHOLD};
use std::sync::{Arc, Weak};

/// [`Run::shard`] of a run in a carrier of a scope's own, whose first page says whose.
const OWN: u32 = u32::MAX - 1;

pub(crate) struct Storage {
    account: Weak<Account>,
    slabs: [SlabClassSlot; SMALL_CLASSES],
    carriers: Carriers<OwnPages>,
}

/// Carriers that begin with the address of their account.
struct OwnPages {
    system: memory::MmapSource,
    account: *const Account,
}

// SAFETY: the address is only written down here; who follows it holds a reference (`release`).
unsafe impl Send for OwnPages {}
unsafe impl Sync for OwnPages {}

impl PageSource for OwnPages {
    fn page(&self) -> usize {
        self.system.page()
    }

    fn map(&self, bytes: usize, align: usize) -> *mut u8 {
        let carrier = self.system.map(bytes, align);
        if !carrier.is_null() {
            // SAFETY: the first page of a new carrier, which holds no run (`Carriers::own`).
            unsafe { carrier.cast::<*const Account>().write(self.account) };
        }
        carrier
    }

    unsafe fn unmap(&self, ptr: *mut u8, bytes: usize, align: usize) {
        // SAFETY: the caller's contract.
        unsafe { self.system.unmap(ptr, bytes, align) };
    }
}

/// Bytes of the pages of a slab that its header and first `slots` blocks lie in.
fn slab_pages(slots: usize, stride: usize) -> usize {
    match slots {
        0 => 0,
        _ => ((SMALL_SLAB_HDR_WORDS + slots * stride) * 8).next_multiple_of(memory::binary_carriers().page()),
    }
}

/// What lay in a container of `account` was freed, with which `freed` bytes went.
///
/// # Safety
/// It held a reference on the account ([`Storage::hold`]), which goes with it.
unsafe fn release(account: *const Account, freed: usize) {
    // SAFETY: the caller's contract.
    let account = unsafe { Arc::from_raw(account) };
    if freed != 0 {
        account.line().post_container(-(freed as i64));
    }
}

impl Storage {
    pub(crate) fn new(account: &Weak<Account>) -> Self {
        let system = memory::MmapSource::system();
        Self {
            account: account.clone(),
            slabs: [const { SlabClassSlot::new() }; SMALL_CLASSES],
            carriers: Carriers::own(OwnPages { system, account: account.as_ptr() }),
        }
    }

    /// For what is made in a container, which grew by `grown` bytes for it.
    fn hold(&self, grown: usize) {
        let account = self.account.upgrade().expect("who allocates is in the scope");
        if grown != 0 {
            account.line().post_container(grown as i64);
        }
        // Its reference; `release` drops it.
        let _ = Arc::into_raw(account);
    }

    fn block(&self, cls: usize, words: usize) -> Option<*mut u64> {
        let (ptr, slots) =
            alloc_from_slab_in::<true>(&self.slabs[cls], cls, self.account.as_ptr(), 0, words, || {
                let slab = memory::alloc_small_slab()?;
                // SAFETY: a new slab. What others left in it would be resident and not charged.
                unsafe { memory::release_slab_pages(slab) };
                Some(slab)
            })?;
        let stride = slab_slot_stride(cls, words);
        let grown = slots.map_or(0, |n| slab_pages(n, stride) - slab_pages(n - 1, stride));
        self.hold(grown);
        Some(ptr)
    }

    fn run(&self, bytes: usize) -> Option<Run> {
        let (run, grown) = self.carriers.place(0, bytes)?;
        self.hold(grown);
        Some(Run { shard: OWN, ..run })
    }

    /// Gives back the containers that nothing lies in; returns their bytes. (On Darwin std allocates
    /// for the first lock of a mutex, here of one that nobody used: not on the account of a scope that ends.)
    pub(crate) fn trim(&self) -> usize {
        shared(|| self.trim_uncharged())
    }

    fn trim_uncharged(&self) -> usize {
        let mut freed = self.carriers.trim();
        for class in &self.slabs {
            let mut class = class.lock().unwrap_or_else(|e| e.into_inner());
            let mut slab = class.partial_head;
            while !slab.is_null() {
                // SAFETY: the slabs of the list are live, and the lock is held; one that holds
                // nothing is no one else's.
                unsafe {
                    let next = (*slab).next;
                    if (*slab).live == 0 {
                        freed += slab_pages((*slab).bump, slab_slot_stride((*slab).cls as usize, (*slab).words as usize));
                        class.unlink_partial(slab);
                        #[cfg(test)]
                        {
                            class.live_slabs -= 1;
                        }
                        crate::alloc_info::carrier_drop(SMALL_SLAB_BYTES, true);
                        memory::free_small_slab(slab.cast());
                    }
                    slab = next;
                }
            }
        }
        freed
    }

    /// Slabs and carriers.
    #[cfg(test)]
    pub(crate) fn census(&self) -> (usize, usize) {
        shared(|| {
            let slabs = self.slabs.iter().map(|class| class.lock().unwrap_or_else(|e| e.into_inner()).live_slabs).sum();
            (slabs, self.carriers.census().0)
        })
    }
}

impl Drop for Storage {
    fn drop(&mut self) {
        // No block is left: it would hold a reference.
        self.trim();
    }
}

/// Is what this thread makes for another scope to receive?
pub(crate) fn apart() -> bool {
    with_active(|account| account.is_some_and(|account| account.storage().is_none()))
}

/// The size of a new block of `words`: one that is made [`apart`] gets a size that is no small
/// class, and so an allocation of its own that no pool takes.
pub(super) fn block_words(words: usize) -> usize {
    match apart() && small_class(words).is_some() {
        true => words + 1,
        false => words,
    }
}

/// A block of small class `cls` in a slab of the scope this thread is in, or a shared one.
#[inline]
pub(super) fn alloc_from_slab(cls: usize, words: usize) -> Option<*mut u64> {
    with_active(|account| match account.and_then(Account::storage) {
        Some(own) => own.block(cls, words),
        None => {
            let shard = slab_shard();
            let class = &SLAB_CLASSES[shard][cls];
            alloc_from_slab_in::<true>(class, cls, core::ptr::null(), shard, words, memory::alloc_small_slab)
                .map(|(ptr, _)| ptr)
        }
    })
}

/// # Safety
/// `ptr` came from [`alloc_from_slab`] and is not used afterwards.
#[inline]
pub(super) unsafe fn free_to_slab(ptr: *mut u64) {
    // SAFETY: a block lies in a live slab, whose class, size of blocks, shard and owner never
    // change. The owner is there as long as the block's reference on it.
    unsafe {
        let slab = ((ptr as usize) & !SMALL_SLAB_MASK) as *mut SlabHeader;
        let (cls, owner) = ((*slab).cls as usize, (*slab).owner);
        if owner.is_null() {
            let class = &SLAB_CLASSES[(*slab).shard as usize][cls];
            free_to_slab_in::<true, false>(class, ptr, |p| memory::free_small_slab(p));
            return;
        }
        let words = (*slab).words as usize;
        let own = (*owner).storage().expect("the account of a slab");
        let slots = free_to_slab_in::<true, true>(&own.slabs[cls], ptr, |p| memory::free_small_slab(p));
        release(owner, slab_pages(slots, slab_slot_stride(cls, words)));
    }
}

/// The bytes of `run` that a scope does not pay for by themselves.
pub(crate) fn contained(run: Run) -> usize {
    if run.shard == OWN { run.bytes } else { 0 }
}

/// `bytes` in whole pages, in a carrier of the scope this thread is in or a shared one, or a
/// mapping of their own.
pub(crate) fn alloc_run(bytes: usize) -> Option<Run> {
    with_active(|account| match account.and_then(Account::storage) {
        Some(own) if bytes <= SINGLE_BLOCK_THRESHOLD - own.carriers.page() => own.run(bytes),
        _ => memory::binary_carriers().alloc(memory::carrier_shard(), bytes),
    })
}

/// # Safety
/// `run` came from [`alloc_run`] and is not used afterwards.
pub(crate) unsafe fn free_run(run: Run) {
    // SAFETY: the caller's contract. The first page of a carrier of a scope's own holds the
    // address of the account, which is there as long as the run's reference on it.
    unsafe {
        if run.shard != OWN {
            memory::binary_carriers().free(run);
            return;
        }
        let carrier = run.ptr.wrapping_sub(run.ptr as usize & (CARRIER_BYTES - 1));
        let account = carrier.cast::<*const Account>().read();
        let own = (*account).storage().expect("the account of a carrier");
        let freed = own.carriers.free(Run { shard: 0, ..run });
        release(account, freed);
    }
}
