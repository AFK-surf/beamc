//! Only the accounts with a limit have a register of allocations. Nothing here may
//! allocate through the global allocator, even when a table grows.
use super::{Account, Cell, NonNull};
use crate::pad::FastIdHasher;
use std::alloc::System;
use std::hash::BuildHasherDefault;
use std::sync::Arc;

type Blocks = hashbrown::HashMap<usize, usize, BuildHasherDefault<FastIdHasher>, System>;

pub(super) struct Register {
    blocks: Blocks,
    bytes: i64,
    // Fields drop in declaration order. Release the storage before restoring
    // the idle threshold, including on unwind before the scope is published.
    #[cfg(not(target_arch = "wasm32"))]
    scope: Option<crate::fatal::OpenScope>,
}

impl Register {
    pub(super) const fn new() -> Self {
        Self {
            blocks: Blocks::with_hasher_in(BuildHasherDefault::new(), System),
            bytes: 0,
            #[cfg(not(target_arch = "wasm32"))]
            scope: None,
        }
    }

    fn used(&self) -> i64 {
        self.bytes + self.blocks.allocation_size() as i64
    }

    fn put(&mut self, address: usize, size: usize) {
        // A free elsewhere can leave a charge behind. Reuse proves that block is gone.
        if self.blocks.len() == self.blocks.capacity() && self.blocks.try_reserve(1).is_err() {
            crate::fatal::out_of_memory(self.blocks.allocation_size());
        }
        self.bytes += size as i64 - self.blocks.insert(address, size).unwrap_or(0) as i64;
    }

    fn take(&mut self, ptr: *mut u8) -> usize {
        let size = self.blocks.remove(&ptr.addr()).unwrap_or(0);
        self.bytes -= size as i64;
        size
    }
}

thread_local! {
    // Unlike LINE this is null even on a scheduler that has already used a root stripe.
    // Never look up the runtime (which can itself allocate) inside GlobalAlloc.
    static ACTIVE: Cell<Option<NonNull<Account>>> = const { Cell::new(None) };
}

pub(crate) struct Previous(Option<NonNull<Account>>);

impl Drop for Previous {
    fn drop(&mut self) {
        ACTIVE.with(|a| a.set(self.0));
    }
}

pub(super) fn select(account: Option<&Account>) -> Previous {
    Previous(ACTIVE.with(|a| a.replace(account.map(NonNull::from))))
}

/// Fill an instance or worker cache. Its storage outlives the caller. Keep the
/// current namespace and process unchanged, including during unwinding.
pub(crate) fn shared<T>(f: impl FnOnce() -> T) -> T {
    let _outside = select(None);
    f()
}

/// Keep the ordinary Vec::push capacity test on the pool hit path. Only a
/// refill can allocate, and only the refill needs to change accounts.
#[inline]
pub(crate) fn cache_push<T>(cache: &mut Vec<T>, item: T) {
    if cache.len() == cache.capacity() {
        shared(|| cache.push(item));
    } else {
        cache.push(item);
    }
}

#[inline]
pub(crate) fn with_active<T>(f: impl FnOnce(Option<&Account>) -> T) -> T {
    // SAFETY: the scope (or the temporary account of an incoming message)
    // outlives its selection. The reference cannot escape the call.
    f(active().map(|p| unsafe { p.as_ref() }))
}

/// Not inline where there are threads: a function that allocates on the stack of a process may give
/// up its turn and go on on another thread. It must not keep the address of what the first one had.
#[cfg_attr(not(target_arch = "wasm32"), inline(never))]
#[cfg_attr(target_arch = "wasm32", inline)]
fn active() -> Option<NonNull<Account>> {
    ACTIVE.try_with(Cell::get).ok().flatten()
}

/// Takes an allocation out of the account's register, for one who counts it from now on; returns
/// its bytes, which the account still holds.
pub(crate) fn adopt(ptr: *mut u8) -> i64 {
    with_active(|account| account.map_or(0, |account| account.quietly(|r| r.take(ptr)).1 as i64))
}

impl Account {
    /// Only a new scope holds the gate open. Temporary message accounts
    /// borrow the lifetime of a scope that is already open.
    pub(crate) fn for_scope(limit: u64) -> Arc<Self> {
        Arc::new_cyclic(|_me| {
            #[allow(unused_mut)]
            let mut account = Self::limited(limit);
            #[cfg(not(target_arch = "wasm32"))]
            {
                account.register.lock().unwrap_or_else(|e| e.into_inner()).scope = Some(crate::fatal::open_scope());
            }
            #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
            {
                account.storage = Some(Box::new(super::Storage::new(_me)));
            }
            account
        })
    }

    pub(crate) fn allocated(&self, ptr: *mut u8, size: usize) {
        if !ptr.is_null() {
            self.change(|r| r.put(ptr.addr(), size));
            // Whoever makes it goes on to fill it. (So do those of heap blocks and carriers.)
            crate::scope::pass_wide(size / size_of::<u64>());
        }
    }

    pub(crate) fn freeing(&self, ptr: *mut u8) -> usize {
        self.change(|r| r.take(ptr))
    }

    fn change<T>(&self, f: impl FnOnce(&mut Register) -> T) -> T {
        let (delta, result) = self.quietly(f);
        if delta != 0 {
            self.line().post(delta);
        }
        result
    }

    /// Changes the register; the caller posts the difference it makes, which comes first.
    fn quietly<T>(&self, f: impl FnOnce(&mut Register) -> T) -> (i64, T) {
        let mut r = self.register.lock().unwrap_or_else(|e| e.into_inner());
        let before = r.used();
        let result = f(&mut r);
        (r.used() - before, result)
    }

    /// Hands all that this temporary account counts over to the account this thread counts in.
    ///
    /// Two things are in what an account with a register holds because of the register: the live
    /// allocations that are in it, and the table that lists them (its capacity). The allocations
    /// go over. The table of this account does not, for it goes with the account; the recipient's
    /// may have to grow instead. `lend` is told the bytes of all that goes over and of that
    /// growth, which are for a sender to pay, and returns by how much the recipient is relieved.
    /// The recipient posts one difference: what is in no register, what its own register changed
    /// by (allocations and growth), and the relief.
    pub(crate) fn transfer(&mut self, lend: impl FnOnce(i64) -> i64) {
        let total = self.used();
        let made = self.register.get_mut().unwrap_or_else(|e| e.into_inner());
        let (registered, capacity) = (made.used(), made.blocks.allocation_size() as i64);
        let (posted, grown) = with_active(|receiver| {
            receiver.map_or((0, 0), |receiver| {
                receiver.quietly(|r| {
                    let before = r.blocks.allocation_size();
                    for (address, size) in made.blocks.drain() {
                        r.put(address, size);
                    }
                    (r.blocks.allocation_size() - before) as i64
                })
            })
        });
        let relief = lend(total - capacity + grown);
        super::line().merge(self.line(), total - registered + posted + relief);
    }

    /// Nobody can enter again. Drop a single System allocation, including all
    /// stale entries, without scanning the live objects or touching outstanding loans.
    pub(crate) fn discard(&self) {
        self.change(|r| *r = Register::new());
        #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
        if let Some(storage) = self.storage() {
            self.line().post_container(-(storage.trim() as i64));
        }
    }
}

#[cfg(test)]
impl Account {
    pub(crate) fn outside_register(&self) -> i64 {
        self.other() - self.registered()
    }

    pub(crate) fn registered(&self) -> i64 {
        self.register.lock().unwrap().used()
    }

    pub(crate) fn live_allocations(&self) -> (i64, usize, usize) {
        let register = self.register.lock().unwrap();
        let capacity = register.blocks.allocation_size();
        (self.live() - capacity as i64, register.blocks.len(), capacity)
    }
}
