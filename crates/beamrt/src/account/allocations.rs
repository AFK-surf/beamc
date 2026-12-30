//! Only the accounts with a limit have a register of allocations. Nothing here may
//! allocate through the global allocator, even when a table grows.
use super::{Account, Cell, NonNull};
use crate::pad::FastIdHasher;
use std::alloc::System;
use std::hash::BuildHasherDefault;

type Blocks = hashbrown::HashMap<usize, usize, BuildHasherDefault<FastIdHasher>, System>;

pub(super) struct Register {
    blocks: Blocks,
    /// How many places the table has at most, by the blocks there were at once. When it doubles
    /// depends on where they lie, for what is taken out leaves marks; but it does only when more than
    /// half full, and never shrinks. The account is charged for as many.
    places: usize,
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
            places: 0,
            bytes: 0,
            #[cfg(not(target_arch = "wasm32"))]
            scope: None,
        }
    }

    fn used(&self) -> i64 {
        self.bytes + self.storage() as i64
    }

    fn storage(&self) -> usize {
        // Each has a byte beside the table, and the table 16 more.
        if self.places == 0 { 0 } else { self.places * (size_of::<(usize, usize)>() + 1) + 16 }
    }

    /// How many blocks the table has room for without another half.
    fn half(&self) -> usize {
        if self.places < 8 { self.places / 4 } else { self.places / 16 * 7 }
    }

    fn put(&mut self, address: usize, size: usize) {
        // A free elsewhere can leave a charge behind. Reuse proves that block is gone.
        if self.blocks.len() == self.blocks.capacity()
            && !self.blocks.contains_key(&address)
            && self.blocks.try_reserve(1).is_err()
        {
            crate::fatal::out_of_memory(self.blocks.allocation_size());
        }
        self.bytes += size as i64 - self.blocks.insert(address, size).unwrap_or(0) as i64;
        while self.blocks.len() > self.half() {
            self.places = (2 * self.places).max(4);
        }
        debug_assert!(self.blocks.allocation_size() <= self.storage());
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

/// Takes a lock once. Darwin's mutex may not move, so std allocates it when it is first taken. The
/// owner of what all scopes use does that as it is made: else it is charged to the scope that comes
/// first, and to its end.
pub(crate) fn make_lock<T: ?Sized>(lock: &std::sync::Mutex<T>) {
    drop(lock.lock().unwrap_or_else(|e| e.into_inner()));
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

#[inline]
pub(crate) fn freeing(ptr: *mut u8) {
    with_active(|account| {
        if let Some(account) = account {
            account.freeing(ptr);
        }
    });
}

impl Account {
    /// Only a new scope holds the gate open. Temporary message accounts
    /// borrow the lifetime of a scope that is already open.
    pub(crate) fn for_scope(limit: u64) -> Self {
        let account = Self::limited(limit);
        #[cfg(not(target_arch = "wasm32"))]
        {
            account.register.lock().unwrap_or_else(|e| e.into_inner()).scope = Some(crate::fatal::open_scope());
        }
        account
    }

    pub(crate) fn allocated(&self, ptr: *mut u8, size: usize) {
        if !ptr.is_null() {
            self.change(|r| r.put(ptr.addr(), size));
        }
    }

    pub(crate) fn freeing(&self, ptr: *mut u8) -> usize {
        self.change(|r| {
            let size = r.blocks.remove(&ptr.addr()).unwrap_or(0);
            r.bytes -= size as i64;
            size
        })
    }

    fn change<T>(&self, f: impl FnOnce(&mut Register) -> T) -> T {
        let mut r = self.register.lock().unwrap_or_else(|e| e.into_inner());
        let before = r.used();
        let result = f(&mut r);
        let delta = r.used() - before;
        if delta != 0 {
            self.line().add_other(delta);
        }
        result
    }

    /// Transfer the live allocations, excluding the temporary register itself.
    /// Relieve the recipient before posting any charges. A queue that grows
    /// the recipient's register must count that growth against the sender too.
    pub(crate) fn transfer(&mut self, lend: impl FnOnce(i64)) {
        let total = self.used();
        let made = self.register.get_mut().unwrap_or_else(|e| e.into_inner());
        let bytes = total - made.storage() as i64;
        self.lines[0].other.shift(-made.used());
        with_active(|receiver| match receiver {
            None => lend(bytes),
            Some(receiver) => receiver.change(|r| {
                let before = r.storage();
                for (address, size) in made.blocks.drain() {
                    r.put(address, size);
                }
                lend(bytes + (r.storage() - before) as i64);
            }),
        });
        super::line().merge(self.line());
    }

    /// Nobody can enter again. Drop a single System allocation, including all
    /// stale entries, without scanning the live objects or touching outstanding loans.
    pub(crate) fn discard(&self) {
        self.change(|r| *r = Register::new());
    }
}

#[cfg(test)]
impl Account {
    pub(crate) fn outside_register(&self) -> i64 {
        self.other() - self.register.lock().unwrap().used()
    }

    pub(crate) fn live_allocations(&self) -> (i64, usize, usize) {
        let register = self.register.lock().unwrap();
        let capacity = register.storage();
        (self.used() - capacity as i64, register.blocks.len(), capacity)
    }
}
