//! Only the accounts with a limit have a register of allocations. Nothing here may
//! allocate through the global allocator, even when a table grows.
use super::{Account, Cell, NonNull};
use crate::pad::FastIdHasher;
use std::alloc::System;
use std::hash::BuildHasherDefault;

type Blocks = hashbrown::HashMap<usize, usize, BuildHasherDefault<FastIdHasher>, System>;

/// The live allocations of a decoded message, moved while its fragment is still private.
pub(crate) struct MovingAllocations {
    entries: hashbrown::hash_map::IntoIter<usize, usize, System>,
    bytes: i64,
}

impl MovingAllocations {
    /// Moves a bounded number of entries into the current account. Each increase in the
    /// receiving account is covered before it takes effect. The caller keeps the sender's
    /// charge until it can put the loan in the message.
    pub(crate) fn lend_step(&mut self, made: &Account, budget: &mut usize) -> Option<i64> {
        if *budget == 0 {
            return None;
        }
        with_active(|receiver| match receiver {
            Some(receiver) => receiver.change(|r| {
                let before = r.used();
                while *budget != 0 {
                    let Some((address, size)) = self.entries.next() else { break };
                    r.put(address, size);
                    *budget -= 1;
                }
                let moved = r.used() - before;
                super::other(-moved);
                self.bytes += moved;
            }),
            None => {
                // The root does not keep an allocation register.
                for (_, size) in self.entries.by_ref().take(*budget) {
                    self.bytes += size as i64;
                    *budget -= 1;
                }
            }
        });
        if self.entries.len() != 0 {
            return None;
        }
        let direct = made.used();
        super::other(-direct);
        super::line().merge(made.line());
        Some(self.bytes + direct)
    }
}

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

    /// Freezes a temporary account so its register can be moved without holding a lock
    /// across turns. Only the still-private fragment may refer to these allocations.
    pub(crate) fn move_allocations(&mut self) -> MovingAllocations {
        let made = self.register.get_mut().unwrap_or_else(|e| e.into_inner());
        self.lines[0].other.shift(-made.used());
        made.bytes = 0;
        let empty = Blocks::with_hasher_in(BuildHasherDefault::new(), System);
        MovingAllocations {
            entries: core::mem::replace(&mut made.blocks, empty).into_iter(),
            bytes: 0,
        }
    }

    /// Transfer the live allocations, excluding the temporary register itself.
    /// Relieve the recipient before posting any charges. A queue that grows
    /// the recipient's register must count that growth against the sender too.
    pub(crate) fn transfer(&mut self, lend: impl FnOnce(i64)) {
        let total = self.used();
        let made = self.register.get_mut().unwrap_or_else(|e| e.into_inner());
        let bytes = total - made.blocks.allocation_size() as i64;
        self.lines[0].other.shift(-made.used());
        with_active(|receiver| match receiver {
            None => lend(bytes),
            Some(receiver) => receiver.change(|r| {
                let before = r.blocks.allocation_size();
                for (address, size) in made.blocks.drain() {
                    r.put(address, size);
                }
                lend(bytes + (r.blocks.allocation_size() - before) as i64);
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

    /// All that is held but the storage of the register, the number of allocations, and that storage. When
    /// it grows depends on where they lie, for what is taken out may leave a mark.
    pub(crate) fn live_allocations(&self) -> (i64, usize, usize) {
        let register = self.register.lock().unwrap();
        let capacity = register.blocks.allocation_size();
        assert_eq!(register.used(), (register.blocks.values().sum::<usize>() + capacity) as i64);
        (self.used() - capacity as i64, register.blocks.len(), capacity)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SIZE: usize = 64;

    fn at(i: usize) -> *mut u8 {
        std::ptr::without_provenance_mut(SIZE * (i + 1))
    }

    /// The bytes an account is charged beside `blocks` blocks of [`SIZE`], and the storage its register has.
    fn beside(account: &Account, blocks: usize) -> (i64, i64) {
        let register = account.register.lock().unwrap();
        assert_eq!(register.blocks.len(), blocks);
        (account.used() - (blocks * SIZE) as i64, register.blocks.allocation_size() as i64)
    }

    /// The account pays for the register what that takes, no less and no more: as it grows, when most of it is
    /// empty again, when it takes over another's blocks, and when it is dropped.
    #[test]
    fn a_register_is_charged_for_the_storage_it_has() {
        const BLOCKS: usize = 100_000;
        let account = Account::limited(1 << 30);
        for i in 0..BLOCKS {
            account.allocated(at(i), SIZE);
            // (Often enough to see it before and after each time it grows.)
            if i < 1000 || i % 997 == 0 || (i + 1).is_power_of_two() {
                let (charged, storage) = beside(&account, i + 1);
                assert_eq!(charged, storage, "{} blocks", i + 1);
            }
        }
        for i in 1000..BLOCKS {
            assert_eq!(account.freeing(at(i)), SIZE);
        }
        let (charged, storage) = beside(&account, 1000);
        assert!(charged == storage && storage > (BLOCKS * size_of::<(usize, usize)>()) as i64, "{charged} {storage}");

        // A message of `n` blocks comes to a scope that has some; the loan is what the scope is charged more.
        for n in [0, 1, 100, 5000] {
            let receiver = Account::limited(1 << 30);
            (0..10).for_each(|i| receiver.allocated(at(i), SIZE));
            let before = receiver.used();
            let mut made = Account::limited(1 << 30);
            (10..10 + n).for_each(|i| made.allocated(at(i), SIZE));
            let mut lent = 0;
            {
                let _in = select(Some(&receiver));
                made.transfer(|bytes| lent = bytes);
            }
            assert_eq!((made.used(), receiver.used() - before), (0, lent), "{n} blocks");
            let (charged, storage) = beside(&receiver, 10 + n);
            assert_eq!(charged, storage, "{n} blocks");
            receiver.discard();
            assert_eq!(receiver.used(), 0);
        }
        account.discard();
        assert_eq!(account.used(), 0);
    }
}
