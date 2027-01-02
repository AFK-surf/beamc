//! Process mailboxes.
//!
//! * [`SignalQueue`] — 16-byte MPSC inbound queue that serializes head publish/detach with
//!   a short critical-section 1-bit lock in `state` (eliminating ABA and pointer-provenance
//!   risks), uses a lock-free `SeqCst` count check for empty-queue fast paths and Dekker wakeup
//!   ordering, and batches node-pool overflow/refill across threads through a bounded
//!   `NODE_DEPOT`. All signals of a process (messages, EEP-76 priority messages, exits, links,
//!   monitors) share one queue so signal order is kept; a priority counter makes the receiver
//!   fetch them before scanning on.
//! * [`MsgQueue`] — the receiver-private message queue with two intrusive lists in a slab:
//!   the priority sub-queue (always scanned first) and the ordinary queue. Selective
//!   receive keeps one cursor per list ("next unexamined node"), so newly arriving messages
//!   are examined without rescanning, priority messages bypass any number of queued
//!   ordinary messages in O(1), and OTP 28/29 `recv_marker` reserve/bind/use/clear place the
//!   cursors at a marker node in O(1) (fixed 8-slot cursor table, oldest evicted).

use crate::binary::OwnedRcBinary;
use crate::heap::{self, HeapFrag, OwnedTerm, TermAlloc};
use crate::scope::Places;
use crate::term::Eterm;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{RefCell, UnsafeCell};
use std::num::NonZeroU64;
use std::ptr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

pub enum ExitKind {
    Link,
    /// The exit of a linked port that a process closed (`erlang:port_close/1`): unlike that of a
    /// port ending by itself, the program's first process is not told of it unless it traps exits
    /// (`exports::is_first_process`).
    PortClosed,
    Direct { kill_self_on_normal: bool },
    Alias { id: u64, priority: bool },
}

/// A local message with no pointers into the sender's heap. It becomes a canonical
/// BEAM term when the receiver drains the signal queue.
pub struct InlineMessage(InlineMessageKind);

enum InlineMessageKind {
    Tuple1(Eterm),
    Tuple2(Eterm, Eterm),
    Tuple3(Eterm, Eterm, Eterm),
    Binary(OwnedRcBinary, usize),
    BinaryFirst(OwnedRcBinary, usize, Eterm),
    BinaryLast(OwnedRcBinary, usize, Eterm),
}

// SAFETY: tuple fields are immediates, and each binary owns the same independent
// off-heap reference as a copied ProcBin in an ordinary message fragment.
unsafe impl Send for InlineMessage {}

impl InlineMessage {
    pub(crate) fn from_term(term: Eterm) -> Option<Self> {
        use InlineMessageKind::*;
        if !term.is_boxed() || heap::is_literal(term.ptr_addr()) {
            return None;
        }
        let inline = if term.is_tuple() {
            match *term.tuple_elems() {
                [a] if a.is_immed() => Tuple1(a),
                [a, b] if a.is_immed() && b.is_immed() => Tuple2(a, b),
                [a, b] if a.is_immed() => {
                    let (binary, bytes) = OwnedRcBinary::retain_term(b)?;
                    BinaryLast(binary, bytes, a)
                }
                [a, b] if b.is_immed() => {
                    let (binary, bytes) = OwnedRcBinary::retain_term(a)?;
                    BinaryFirst(binary, bytes, b)
                }
                [a, b, c] if a.is_immed() && b.is_immed() && c.is_immed() => Tuple3(a, b, c),
                _ => return None,
            }
        } else {
            let (binary, bytes) = OwnedRcBinary::retain_term(term)?;
            Binary(binary, bytes)
        };
        Some(Self(inline))
    }

    pub(crate) fn words(&self) -> usize {
        use InlineMessageKind::*;
        match self.0 {
            Tuple1(_) => 2,
            Tuple2(..) | Binary(..) => 3,
            Tuple3(..) => 4,
            BinaryFirst(..) | BinaryLast(..) => 6,
        }
    }

    pub(crate) fn materialize(self, alloc: &mut impl TermAlloc) -> Eterm {
        use InlineMessageKind::*;
        match self.0 {
            Tuple1(a) => heap::make_tuple(alloc, &[a]),
            Tuple2(a, b) => heap::make_tuple(alloc, &[a, b]),
            Tuple3(a, b, c) => heap::make_tuple(alloc, &[a, b, c]),
            Binary(binary, bytes) => heap::make_refc_binary(alloc, binary.into_raw(), bytes),
            BinaryFirst(binary, bytes, immediate) => {
                heap::make_refc_binary_pair(alloc, binary, bytes, immediate, true)
            }
            BinaryLast(binary, bytes, immediate) => {
                heap::make_refc_binary_pair(alloc, binary, bytes, immediate, false)
            }
        }
    }
}

/// Signals delivered to a process.
pub enum Signal {
    Msg(OwnedTerm),
    InlineMsg(InlineMessage),
    /// Multiple ordinary messages sharing a single `HeapFrag` (e.g. batched TCP frames
    /// from one `pump_read` call), preserving exact FIFO order with 1 `attach_frag`.
    MsgBatch {
        frag: HeapFrag,
        terms: Vec<Eterm>,
    },
    ProcessRequest(crate::process_request::Request),
    SystemTask(crate::process_request::Request),
    LiteralSweep,
    RequestComplete,
    /// Message sent to an alias (`ref` id); dropped if the alias is not active.
    AliasMsg {
        alias: u64,
        msg: OwnedTerm,
    },
    /// A message from a process of another scope, sent to alias `alias` if any. Its fragment has
    /// the loan it came with (`scope::received`).
    Foreign {
        alias: Option<NonZeroU64>,
        priority: bool,
        msg: OwnedTerm,
        node: UncountedNode,
    },
    /// EEP-76 priority message (sent with `[priority]` to a priority alias).
    PrioMsg {
        alias: u64,
        msg: OwnedTerm,
    },
    Exit {
        from: Eterm,
        reason: OwnedTerm,
        kind: ExitKind,
    },
    Link {
        from: Eterm,
    },
    Unlink {
        from: Eterm,
    },
    Monitor {
        from: Eterm,
        ref_id: u64,
        priority: bool,
    },
    /// The monitored process (or port) of monitor `ref_id` is gone. The `'DOWN'` message names
    /// the target the monitor recorded.
    MonitorDown {
        ref_id: u64,
        reason: OwnedTerm,
    },
    Demonitor {
        from: Eterm,
        ref_id: u64,
    },
    /// A link or exit signal from a process of another node. Its identifiers are boxed terms,
    /// so they travel owned, not as words pointing into the distribution receiver's heap.
    Remote(Box<RemoteSignal>),
}

/// Signals from a process of another node (see [`Signal::Remote`]).
pub enum RemoteSignal {
    Link {
        from: OwnedTerm,
    },
    Unlink {
        from: OwnedTerm,
    },
    /// A link exit (`link`) or an `exit/2` signal.
    Exit {
        from: OwnedTerm,
        reason: OwnedTerm,
        link: bool,
    },
    /// The answer to spawn request `ref_id` of the receiving process, OTP's spawn reply
    /// signal (`erl_proc_sig_queue.c` `handle_dist_spawn_reply`): `result` is the new
    /// process or the error reason. On success the process takes the link (`link`) and the
    /// monitor (`monitor`) the request asked for, which the connection already holds, before
    /// the reply message `{Tag, Ref, ok | error, Result}`. `tag` is `None` when the request
    /// asked for no such message (`{reply, ...}`).
    SpawnReply {
        ref_id: u64,
        result: OwnedTerm,
        link: bool,
        monitor: bool,
        /// The request asked for a monitor (its tag and alias are to be forgotten when the
        /// reply brings none).
        monitor_requested: bool,
        /// Custom DOWN tag of the pending monitor, separate from the reply tag.
        monitor_tag: Option<OwnedTerm>,
        priority: bool,
        tag: Option<OwnedTerm>,
    },
}

struct Node {
    next: *mut Node,
    sig: Signal,
}

// A new signal variant must not grow the signal or its queue node (both stay within one
// cache line).
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Signal>() == 40);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Node>() == 48);

const NODE_POOL_MAX: usize = 256;
const NODE_DEPOT_MAX: usize = 4096;

struct RawNodePtr(*mut Node);
// A cached signal node has a single owner while parked in the depot.
unsafe impl Send for RawNodePtr {}

struct NodeDepot {
    nodes: Mutex<Vec<RawNodePtr>>,
    /// Approximate count of parked nodes (read without the lock to skip empty depots).
    len: AtomicUsize,
}

static NODE_DEPOT: NodeDepot = NodeDepot {
    nodes: Mutex::new(Vec::new()),
    len: AtomicUsize::new(0),
};

impl NodeDepot {
    fn put_batch(&self, batch: impl Iterator<Item = *mut Node>) {
        let mut overflow = Vec::new();
        {
            let mut parked = self.nodes.lock().unwrap_or_else(|e| e.into_inner());
            let room = NODE_DEPOT_MAX.saturating_sub(parked.len());
            let mut added = 0;
            for p in batch {
                if added < room {
                    parked.push(RawNodePtr(p));
                    added += 1;
                } else {
                    overflow.push(p);
                }
            }
            self.len.store(parked.len(), Ordering::Relaxed);
        }
        if !overflow.is_empty() {
            let layout = Layout::new::<Node>();
            for p in overflow {
                // SAFETY: each pointer was allocated with `Layout::new::<Node>()`
                // and its `Node` value has already been moved out.
                unsafe { System.dealloc(p.cast(), layout) };
            }
        }
    }

    fn refill(&self, pool: &mut NodePool) -> Option<*mut Node> {
        let local = &mut pool.nodes;
        if self.len.load(Ordering::Relaxed) == 0 {
            return None;
        }
        let mut parked = self.nodes.lock().unwrap_or_else(|e| e.into_inner());
        let first = parked.pop()?.0;
        let room = (NODE_POOL_MAX / 2).saturating_sub(local.len());
        let extra = parked.len().min(room);
        let start = parked.len() - extra;
        crate::account::allocations::shared(|| local.extend(parked.drain(start..).map(|r| r.0)));
        self.len.store(parked.len(), Ordering::Relaxed);
        pool.taken += 1 + extra as isize;
        Some(first)
    }
}

/// A thread's free nodes.
struct NodePool {
    nodes: Vec<*mut Node>,
    /// Nodes this thread got from elsewhere, less those it gave away: with the free ones taken
    /// off, how many more it put into queues than it took out.
    taken: isize,
}

impl NodePool {
    #[inline(always)]
    fn put(&mut self, node: *mut Node) {
        if self.nodes.len() >= NODE_POOL_MAX {
            self.give_half();
        }
        crate::account::allocations::cache_push(&mut self.nodes, node);
    }

    #[cold]
    #[inline(never)]
    fn give_half(&mut self) {
        let n = self.nodes.len().div_ceil(2);
        // (On Darwin a lock is an allocation, too, when it is first taken.)
        crate::account::allocations::shared(|| NODE_DEPOT.put_batch(self.nodes.drain(..n)));
        self.taken -= n as isize;
    }
}

/// Bytes of the signals this thread put into queues, less those it took out of them, since it
/// last asked.
pub(crate) fn signal_bytes_queued() -> i64 {
    NODE_POOL.with_borrow_mut(|pool| {
        let free = pool.nodes.len() as isize;
        let queued = std::mem::replace(&mut pool.taken, free) - free;
        (queued * SIGNAL_BYTES as isize) as i64
    })
}

/// In a signal that the receiver's account does not count, because its sender pays for it.
pub struct UncountedNode(());

impl UncountedNode {
    pub(crate) fn new() -> Self {
        NODE_POOL.with_borrow_mut(|pool| pool.taken -= 1);
        Self(())
    }
}

impl Drop for UncountedNode {
    fn drop(&mut self) {
        let _ = NODE_POOL.try_with(|pool| pool.borrow_mut().taken += 1);
    }
}

/// Bytes of one queued signal.
pub(crate) const SIGNAL_BYTES: usize = size_of::<Node>();

impl Drop for NodePool {
    fn drop(&mut self) {
        let layout = Layout::new::<Node>();
        for p in self.nodes.drain(..) {
            // SAFETY: each cached pointer was allocated with `Layout::new::<Node>()`
            // and its `Node` value has already been moved out.
            unsafe { System.dealloc(p.cast(), layout) };
        }
    }
}

thread_local! {
    static NODE_POOL: RefCell<NodePool> = const { RefCell::new(NodePool { nodes: Vec::new(), taken: 0 }) };
}

#[inline]
fn alloc_signal_node(sig: Signal) -> *mut Node {
    let p = NODE_POOL
        .try_with(|pool| {
            let mut pool = pool.borrow_mut();
            pool.nodes.pop().or_else(|| NODE_DEPOT.refill(&mut pool))
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let layout = Layout::new::<Node>();
            // The pool owns the nodes across threads and scopes. Like heap
            // blocks, they count on checkout (signal_bytes_queued).
            // SAFETY: `Node` is non-zero-sized.
            let raw = unsafe { System.alloc(layout) } as *mut Node;
            if raw.is_null() {
                crate::fatal::out_of_memory(layout.size());
            }
            let _ = NODE_POOL.try_with(|pool| pool.borrow_mut().taken += 1);
            raw
        });
    // SAFETY: `p` is uniquely owned, properly aligned, and valid for writes of `Node`.
    unsafe {
        p.write(Node {
            next: ptr::null_mut(),
            sig,
        });
    }
    p
}

#[inline]
fn recycle_signal_node(p: *mut Node) {
    let kept = NODE_POOL
        .try_with(|pool| {
            pool.borrow_mut().put(p);
            true
        })
        .unwrap_or(false);
    if !kept {
        // SAFETY: `p` was allocated with `Layout::new::<Node>()` and its payload was moved out.
        unsafe { System.dealloc(p.cast(), Layout::new::<Node>()) };
    }
}

/// Nodes whose signals were moved out, linked by their `next`: they go back to the thread's pool a
/// batch at a time, and what is left of one when this is dropped.
struct EmptyNodes {
    first: *mut Node,
    len: usize,
}

impl EmptyNodes {
    const BATCH: usize = 64;

    /// # Safety
    /// `node` belongs to the caller, and its signal was moved out.
    #[inline]
    unsafe fn push(&mut self, node: *mut Node) {
        // SAFETY: as the caller says.
        unsafe { (*node).next = self.first };
        self.first = node;
        self.len += 1;
        if self.len == Self::BATCH {
            self.recycle();
        }
    }

    #[inline]
    fn recycle(&mut self) {
        self.len = 0;
        let mut node = std::mem::replace(&mut self.first, ptr::null_mut());
        let _ = NODE_POOL.try_with(|pool| {
            let mut pool = pool.borrow_mut();
            while !node.is_null() {
                // SAFETY: a node given to `push`, which nothing else has.
                let next = unsafe { (*node).next };
                pool.put(node);
                node = next;
            }
        });
        // The thread is ending, its pool is gone.
        while !node.is_null() {
            // SAFETY: as above; every node was allocated with this layout.
            unsafe {
                let next = (*node).next;
                System.dealloc(node.cast(), Layout::new::<Node>());
                node = next;
            }
        }
    }
}

impl Drop for EmptyNodes {
    #[inline]
    fn drop(&mut self) {
        if !self.first.is_null() {
            self.recycle();
        }
    }
}

/// Panic-safe guard for an in-place reversed chain of detached `SignalQueue` nodes.
struct DrainGuard {
    cur: *mut Node,
}

impl Drop for DrainGuard {
    fn drop(&mut self) {
        while !self.cur.is_null() {
            let p = self.cur;
            // SAFETY: every remaining node in `self.cur` is owned exclusively by this guard.
            let node = unsafe { ptr::read(p) };
            self.cur = node.next;
            recycle_signal_node(p);
            drop(node.sig);
        }
    }
}

pub(crate) struct SignalCleanup {
    incoming: DrainGuard,
    reversed: DrainGuard,
}

// SAFETY: both chains are detached and owned exclusively by the exiting process.
unsafe impl Send for SignalCleanup {}

impl SignalCleanup {
    /// Reverses one node, or visits one signal after restoring arrival order.
    pub(crate) fn step(&mut self, visit: impl FnOnce(Signal)) -> bool {
        unsafe {
            if !self.incoming.cur.is_null() {
                let node = self.incoming.cur;
                self.incoming.cur = (*node).next;
                (*node).next = self.reversed.cur;
                self.reversed.cur = node;
            } else if !self.reversed.cur.is_null() {
                let node = self.reversed.cur;
                let value = ptr::read(node);
                self.reversed.cur = value.next;
                recycle_signal_node(node);
                visit(value.sig);
            } else {
                return true;
            }
        }
        false
    }
}

const SIGNAL_LOCKED: usize = 1;
const SIGNAL_COUNT_SHIFT: usize = 1;
const SIGNAL_COUNT_ONE: usize = 1 << SIGNAL_COUNT_SHIFT;

/// Multi-producer single-consumer inbound signal queue (16 bytes, fitting `Shared`'s
/// 64-byte write-hot cache line).
///
/// Head publish and whole-chain detach are serialized by a 1-bit lock in `state`
/// (eliminating Treiber-stack ABA and pointer-provenance hazards when nodes are recycled
/// across threads via [`NODE_DEPOT`]). Empty-queue checks are lock-free via the upper
/// 63-bit count in `state` (`SeqCst`, preserving the scheduler's Dekker wakeup protocol).
pub struct SignalQueue {
    head: UnsafeCell<*mut Node>,
    /// Bit 0: `SIGNAL_LOCKED`. Upper bits (`>> 1`): exact pending count, updated only under lock.
    state: AtomicUsize,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<SignalQueue>() == 16);

unsafe impl Send for SignalQueue {}
unsafe impl Sync for SignalQueue {}

impl Default for SignalQueue {
    fn default() -> Self {
        Self::new()
    }
}

impl SignalQueue {
    pub const fn new() -> Self {
        SignalQueue {
            head: UnsafeCell::new(ptr::null_mut()),
            state: AtomicUsize::new(0),
        }
    }

    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn lock_head(&self) -> usize {
        let mut spins = 0u32;
        loop {
            let cur = self.state.load(Ordering::Relaxed);
            if cur & SIGNAL_LOCKED == 0 {
                if self
                    .state
                    .compare_exchange_weak(
                        cur,
                        cur | SIGNAL_LOCKED,
                        Ordering::Acquire,
                        Ordering::Relaxed,
                    )
                    .is_ok()
                {
                    return cur;
                }
            } else if spins < 16 {
                spins += 1;
                core::hint::spin_loop();
            } else {
                crate::sys::thread::yield_now();
            }
        }
    }

    #[inline]
    #[cfg(target_arch = "wasm32")]
    fn lock_head(&self) -> usize {
        let state = self.state.fetch_or(SIGNAL_LOCKED, Ordering::Acquire);
        assert_eq!(state & SIGNAL_LOCKED, 0, "signal-queue lock crossed a Wasm scheduler boundary");
        state
    }

    /// Pushes a signal (any thread).
    pub fn push(&self, sig: Signal) {
        let node = alloc_signal_node(sig);
        let cur = self.lock_head();
        // SAFETY: `SIGNAL_LOCKED` gives exclusive access to `self.head`; `node` is uniquely owned.
        unsafe {
            let head = self.head.get();
            (*node).next = *head;
            *head = node;
        }
        // Release lock and increment count in one `SeqCst` store (Dekker wakeup ordering).
        self.state.store(cur + SIGNAL_COUNT_ONE, Ordering::SeqCst);
    }

    /// Signals waiting to be taken.
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn pending(&self) -> usize {
        self.state.load(Ordering::SeqCst) >> 1
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.state.load(Ordering::SeqCst) == 0
    }

    pub fn approx_len(&self) -> usize {
        self.state.load(Ordering::Relaxed) >> SIGNAL_COUNT_SHIFT
    }

    fn detach(&self) -> (*mut Node, usize) {
        if self.state.load(Ordering::SeqCst) == 0 {
            return (ptr::null_mut(), 0);
        }
        let state = self.lock_head();
        let head = unsafe { core::mem::replace(&mut *self.head.get(), ptr::null_mut()) };
        self.state.store(0, Ordering::SeqCst);
        (head, state >> SIGNAL_COUNT_SHIFT)
    }

    pub(crate) fn detach_for_exit(&self) -> SignalCleanup {
        SignalCleanup {
            incoming: DrainGuard { cur: self.detach().0 },
            reversed: DrainGuard {
                cur: ptr::null_mut(),
            },
        }
    }

    /// Drains every pending signal in arrival order without allocating a `Vec`,
    /// recycling nodes into the calling thread's local pool (overflow batched to `NODE_DEPOT`).
    /// Returns the count drained.
    pub fn drain_all(&self, mut visit: impl FnMut(Signal)) -> usize {
        let (mut p, count) = self.detach();
        if p.is_null() {
            return 0;
        }
        // The stack head is the last signal. Keep it apart and reverse
        // only its predecessors. A singleton has no list to reverse or
        // batch to recycle. No signal is visited until the lock is free.
        // SAFETY: the detached chain is exclusively ours.
        let last = unsafe { ptr::read(p) };
        recycle_signal_node(p);
        if !last.next.is_null() {
            p = last.next;
            let mut rev = ptr::null_mut();
            while !p.is_null() {
                // SAFETY: these are the remaining detached nodes.
                let next = unsafe { (*p).next };
                unsafe { (*p).next = rev };
                rev = p;
                p = next;
            }
            let mut guard = DrainGuard { cur: rev };
            let mut empty = EmptyNodes { first: ptr::null_mut(), len: 0 };
            while !guard.cur.is_null() {
                let cur = guard.cur;
                // SAFETY: advance before the visit. On unwind the guard
                // owns the rest of the chain and last.sig drops normally.
                let node = unsafe { ptr::read(cur) };
                guard.cur = node.next;
                unsafe { empty.push(cur) };
                visit(node.sig);
            }
        }
        visit(last.sig);
        count
    }
    /// Takes every pending signal in arrival order (consumer only).
    pub fn take_all(&self) -> Vec<Signal> {
        let mut out = Vec::new();
        self.drain_all(|sig| out.push(sig));
        out
    }
}

impl Drop for SignalQueue {
    fn drop(&mut self) {
        self.drain_all(drop);
    }
}

// ------------------------------------------------------------------------------------------
// Private queue
// ------------------------------------------------------------------------------------------

const NIL: u32 = u32::MAX;
const PRIO_HEAD: u32 = 0;
const ORD_HEAD: u32 = 1;
const MARKER_SLOTS: usize = 8;

/// Compact 16-byte scan node stored in `MsgQueue::nodes` (4 nodes per 64-byte
/// cache line). Cold `HeapFrag` storage lives in the parallel `MsgQueue::frags`
/// array so selective-receive scans never pull heap fragments into L1D.
#[repr(C)]
#[derive(Clone, Copy)]
struct ScanNode {
    // Heads, markers and free slots use THE_NON_VALUE, which cannot be sent
    // as an Erlang message. Scanning checks the term word directly.
    term: Eterm,
    next: u32,
    prev: u32,
}

const _: () = {
    assert!(core::mem::size_of::<ScanNode>() == 16);
    assert!(core::mem::offset_of!(ScanNode, term) == 0);
    assert!(core::mem::offset_of!(ScanNode, next) == 8);
    assert!(core::mem::offset_of!(ScanNode, prev) == 12);
};

/// What a message takes in the queue, itself left out.
pub(crate) const PLACE_BYTES: usize = size_of::<ScanNode>() + size_of::<HeapFrag>();

impl ScanNode {
    #[inline]
    fn new(term: Eterm) -> Self {
        Self {
            term,
            next: NIL,
            prev: NIL,
        }
    }

    #[inline]
    fn empty() -> Self {
        Self::new(Eterm::THE_NON_VALUE)
    }
}

#[derive(Clone, Copy)]
struct MarkerSlot {
    id: u64,
    /// Bound reference id (0 = reserved, unbound).
    ref_id: u64,
    prio: u32,
    ord: u32,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum MessageQueueData {
    #[default]
    OnHeap,
    OffHeap,
}

impl MessageQueueData {
    pub(crate) fn from_atom(value: Eterm) -> Option<Self> {
        if value == crate::atom!("on_heap") {
            Some(Self::OnHeap)
        } else if value == crate::atom!("off_heap") {
            Some(Self::OffHeap)
        } else {
            None
        }
    }

    pub(crate) fn atom(self) -> Eterm {
        match self {
            Self::OnHeap => crate::atom!("on_heap"),
            Self::OffHeap => crate::atom!("off_heap"),
        }
    }
}

#[derive(Clone, Copy)]
#[repr(u32)]
enum Peeked {
    None = 0,
    Ordinary = 1,
    Priority = 2,
    /// The scan found no message left: any that is there later came after it.
    End = 3,
}

#[repr(C)]
pub struct MsgQueue {
    // ---- Hot selective-receive scan fields (contiguous within one 64-byte line) ----
    // Read only by the owner's receive thunk. Vec growth occurs in alloc.
    scan_nodes: *mut ScanNode,
    prio_len: usize,
    /// Total messages examined by Rust `MsgQueue::peek` (the naked-asm
    /// `beamrt_recv_peek_thunk` fast path omits this counter).
    pub examined: u64,
    cur_ord: u32,
    cur_prio: u32,
    // The successor of the message selected by peeked. Only live while peeked
    // names a lane. Link changes under the owner refresh it before advancing.
    peeked_next: u32,
    // A successful peek leaves its lane's cursor on the returned message.
    // Appending and unlinking markers cannot move a cursor on a message.
    peeked: Peeked,
    // ---- Cold / non-scan fields ----
    nodes: Vec<ScanNode>,
    /// Cold heap fragments indexed in lockstep with `nodes` (`frags.len() == nodes.len()`).
    frags: Vec<HeapFrag>,
    /// Intrusive freelist head threaded through unlinked `ScanNode.next` (`NIL` when empty),
    /// avoiding a separate heap-allocated `Vec<u32>` per process mailbox.
    free_head: u32,
    prio_tail: u32,
    ord_tail: u32,
    attached_prio: u32,
    attached_ord: u32,
    // Last root in each lane known to be stable until the next major collection.
    old_prio: u32,
    old_ord: u32,
    data: MessageQueueData,
    /// Messages came from other scopes.
    foreign: bool,
    len: usize,
    /// How many messages there were when the wait that is suspended began, unless the scan had
    /// come to its end before it ([`Peeked::End`]).
    waiting: Option<usize>,
    markers: Vec<MarkerSlot>,
    next_marker: u64,
    /// What others pay for of the queue, if messages came from other scopes to one with a limit.
    places: Option<Arc<Places>>,
}

// scan_nodes points into this queue's owned allocation. It only travels with the
// queue, and updating the pointer requires exclusive access to that queue.
unsafe impl Send for MsgQueue {}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) mod scan_layout {
    use super::{MsgQueue, Peeked, ScanNode, SignalQueue};
    use core::mem::offset_of;
    #[cfg(target_pointer_width = "64")]
    use std::sync::atomic::AtomicUsize;

    pub(crate) const PEEKED: usize = offset_of!(MsgQueue, peeked);
    pub(crate) const NEXT: usize = offset_of!(MsgQueue, peeked_next);
    pub(crate) const ORD: usize = offset_of!(MsgQueue, cur_ord);
    pub(crate) const PRIO: usize = offset_of!(MsgQueue, cur_prio);
    pub(crate) const NONE: u32 = Peeked::None as u32;
    pub(crate) const ORDINARY: u32 = Peeked::Ordinary as u32;
    pub(crate) const PRIORITY: u32 = Peeked::Priority as u32;
    pub(crate) const END: u32 = Peeked::End as u32;
    pub(crate) const NODES: usize = offset_of!(MsgQueue, scan_nodes);
    pub(crate) const PRIO_LEN: usize = offset_of!(MsgQueue, prio_len);
    pub(crate) const NODE_SHIFT: usize = core::mem::size_of::<ScanNode>().trailing_zeros() as usize;
    pub(crate) const NODE_TERM: usize = offset_of!(ScanNode, term);
    pub(crate) const NODE_NEXT: usize = offset_of!(ScanNode, next);
    pub(crate) const NIL: u32 = super::NIL;
    pub(crate) const INBOUND_STATE: usize = offset_of!(SignalQueue, state);

    const _: () = {
        assert!(cfg!(target_endian = "little"));
        assert!(core::mem::size_of::<ScanNode>() == (1usize << NODE_SHIFT));
        #[cfg(target_pointer_width = "64")]
        assert!(core::mem::size_of::<AtomicUsize>() == 8);
        #[cfg(target_pointer_width = "64")]
        assert!(core::mem::align_of::<AtomicUsize>() == 8);
        assert!(NONE == 0);
        assert!(ORDINARY == 1);
        assert!(PEEKED == NEXT + 4);
        assert!(NEXT.is_multiple_of(8));
    };
}

impl Default for MsgQueue {
    fn default() -> Self {
        Self::new()
    }
}

impl MsgQueue {
    pub fn new() -> Self {
        let mut nodes = vec![ScanNode::empty(), ScanNode::empty()];
        let frags = vec![HeapFrag::default(), HeapFrag::default()];
        MsgQueue {
            scan_nodes: nodes.as_mut_ptr(),
            prio_len: 0,
            examined: 0,
            cur_ord: NIL,
            cur_prio: NIL,
            peeked_next: NIL,
            peeked: Peeked::None,
            nodes,
            frags,
            free_head: NIL,
            prio_tail: PRIO_HEAD,
            ord_tail: ORD_HEAD,
            attached_prio: PRIO_HEAD,
            attached_ord: ORD_HEAD,
            old_prio: PRIO_HEAD,
            old_ord: ORD_HEAD,
            len: 0,
            waiting: None,
            markers: Vec::new(),
            next_marker: 1,
            data: MessageQueueData::default(),
            foreign: false,
            places: None,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }
    pub(crate) fn allocated_bytes(&self) -> usize {
        let message_bytes = self
            .frags
            .iter()
            .map(|frag| frag.allocated_bytes())
            .sum::<usize>();
        message_bytes + self.index_bytes()
    }

    /// Bytes of the queue itself, without the messages.
    pub(crate) fn index_bytes(&self) -> usize {
        self.slot_bytes() + self.markers.capacity() * core::mem::size_of::<MarkerSlot>()
    }

    fn slot_bytes(&self) -> usize {
        debug_assert_eq!(self.nodes.capacity(), self.frags.capacity());
        self.nodes.capacity() * PLACE_BYTES
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    pub fn prio_len(&self) -> usize {
        self.prio_len
    }

    pub(crate) fn data(&self) -> MessageQueueData {
        self.data
    }

    pub(crate) fn set_data(&mut self, data: MessageQueueData) -> MessageQueueData {
        let old = std::mem::replace(&mut self.data, data);
        if old != data {
            self.reset_old_prefix();
        }
        if old != data && data == MessageQueueData::OffHeap {
            self.attached_prio = PRIO_HEAD;
            self.attached_ord = ORD_HEAD;
            self.visit_messages(|msg| {
                // The collector already took this fragment. Give the queue its
                // own copy before the process can collect the old term again.
                if msg.frag.is_empty() {
                    *msg = OwnedTerm::copy_of(msg.term);
                }
            });
        }
        old
    }

    pub(crate) fn visit_messages(&mut self, mut visit: impl FnMut(&mut OwnedTerm)) {
        for head in [PRIO_HEAD, ORD_HEAD] {
            let mut next = self.nodes[head as usize].next;
            while next != NIL {
                let idx = next as usize;
                let term = self.nodes[idx].term;
                next = self.nodes[idx].next;
                if !term.is_non_value() {
                    let mut owned = OwnedTerm {
                        term,
                        frag: std::mem::take(&mut self.frags[idx]),
                    };
                    visit(&mut owned);
                    self.nodes[idx].term = owned.term;
                    self.frags[idx] = owned.frag;
                }
            }
        }
    }

    pub(crate) fn reset_old_prefix(&mut self) {
        self.old_prio = PRIO_HEAD;
        self.old_ord = ORD_HEAD;
    }

    /// Visit roots whose storage may change during a minor collection. The collector
    /// must reset the prefix before a major sweep or if an old object acquired a young edge.
    pub(crate) fn visit_minor_roots(&mut self, mut visit: impl FnMut(&mut Eterm) -> bool) {
        for cursor in [&mut self.old_prio, &mut self.old_ord] {
            let mut next = self.nodes[*cursor as usize].next;
            let mut contiguous = true;
            while let Some(node) = self.nodes.get_mut(next as usize) {
                if !node.term.is_non_value() {
                    let stable = visit(&mut node.term);
                    contiguous &= stable;
                }
                if contiguous {
                    *cursor = next;
                }
                next = node.next;
            }
        }
    }

    /// Adds a message from another scope. Until it is received it is not the process's memory: its
    /// fragment stays with the queue, whatever [`Self::data`] says.
    pub(crate) fn push_foreign(&mut self, msg: OwnedTerm, priority: bool) {
        if !self.foreign {
            self.foreign = true;
            self.places = Places::new(self.slot_bytes());
        }
        if let (Some(places), Some(loan)) = (&self.places, msg.frag.loan()) {
            crate::scope::placed(loan, places);
        }
        self.push(msg, priority);
    }

    /// A collection adopts only the new fragments after its previous visit.
    pub(crate) fn take_pending_fragments(&mut self, mut take: impl FnMut(HeapFrag)) {
        for cursor in [&mut self.attached_prio, &mut self.attached_ord] {
            loop {
                let next = self.nodes[*cursor as usize].next;
                let Some(node) = self.nodes.get(next as usize) else {
                    break;
                };
                let frag = &mut self.frags[next as usize];
                if !node.term.is_non_value() && !(self.foreign && frag.is_lent()) {
                    take(std::mem::take(frag));
                }
                *cursor = next;
            }
        }
    }

    pub(crate) fn terms(&self) -> impl Iterator<Item = Eterm> + '_ {
        [PRIO_HEAD, ORD_HEAD].into_iter().flat_map(|head| {
            std::iter::successors(self.nodes.get(head as usize), |node| {
                self.nodes.get(node.next as usize)
            })
            .map(|node| node.term)
            .filter(|term| !term.is_non_value())
        })
    }

    fn alloc(&mut self, msg: OwnedTerm) -> u32 {
        let node = ScanNode::new(msg.term);
        if self.free_head != NIL {
            let i = self.free_head;
            let idx = i as usize;
            self.free_head = self.nodes[idx].next;
            self.nodes[idx] = node;
            debug_assert!(self.frags[idx].is_default());
            // SAFETY: `unlink` and `clear` always leave free slots as `HeapFrag::default()`
            // (empty chunks + empty MSO, owning no heap resources), so overwriting in place
            // skips a redundant `Drop::drop` check on every message allocation.
            unsafe {
                std::ptr::write(&mut self.frags[idx], msg.frag);
            }
            i
        } else {
            let idx = self.nodes.len();
            if idx == self.nodes.capacity() {
                self.grow();
            }
            // SAFETY: both are as long as each other and have room for one more.
            unsafe {
                self.nodes.as_mut_ptr().add(idx).write(node);
                self.nodes.set_len(idx + 1);
                self.frags.as_mut_ptr().add(idx).write(msg.frag);
                self.frags.set_len(idx + 1);
            }
            idx as u32
        }
    }

    /// Makes the queue twice as large, or a little where the scope has no room for that and ends.
    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let mut more = self.nodes.len();
        debug_assert!(more >= 2 && self.frags.len() == more);
        // Before it grows: what the senders pay of it is not for the scope to have room for.
        let paid = |more: i64| {
            if let Some(places) = &self.places {
                places.change(0, more * PLACE_BYTES as i64);
            }
        };
        paid(more as i64);
        if more > crate::scope::WIDE && !crate::scope::has_room(more * PLACE_BYTES) {
            paid(crate::scope::WIDE as i64 - more as i64);
            more = crate::scope::WIDE;
        }
        self.nodes.reserve_exact(more);
        self.frags.reserve_exact(more);
        // (As the safety of `alloc` rests on it.)
        assert!(self.frags.capacity() >= self.nodes.capacity());
        self.scan_nodes = self.nodes.as_mut_ptr();
    }

    fn link_after_tail(&mut self, prio: bool, idx: u32) {
        let tail = if prio { self.prio_tail } else { self.ord_tail };
        self.nodes[tail as usize].next = idx;
        self.update_peeked_next(tail, idx);
        self.nodes[idx as usize].prev = tail;
        if prio {
            self.prio_tail = idx;
            if self.cur_prio == NIL {
                self.cur_prio = idx;
            }
        } else {
            self.ord_tail = idx;
            if self.cur_ord == NIL {
                self.cur_ord = idx;
            }
        }
    }

    fn unlink(&mut self, idx: u32) -> OwnedTerm {
        let (prev, next) = {
            let n = &self.nodes[idx as usize];
            (n.prev, n.next)
        };
        self.nodes[prev as usize].next = next;
        self.update_peeked_next(prev, next);
        if next != NIL {
            self.nodes[next as usize].prev = prev;
        }
        if self.prio_tail == idx {
            self.prio_tail = prev;
        }
        if self.ord_tail == idx {
            self.ord_tail = prev;
        }
        if self.cur_prio == idx {
            self.cur_prio = next;
        }
        if self.cur_ord == idx {
            self.cur_ord = next;
        }
        if self.attached_prio == idx {
            self.attached_prio = prev;
        }
        if self.attached_ord == idx {
            self.attached_ord = prev;
        }
        if self.old_prio == idx {
            self.old_prio = prev;
        }
        if self.old_ord == idx {
            self.old_ord = prev;
        }
        let freed = ScanNode {
            term: Eterm::THE_NON_VALUE,
            next: self.free_head,
            prev: NIL,
        };
        let node = std::mem::replace(&mut self.nodes[idx as usize], freed);
        let frag = std::mem::take(&mut self.frags[idx as usize]);
        self.free_head = idx;
        OwnedTerm {
            term: node.term,
            frag,
        }
    }

    #[inline]
    fn update_peeked_next(&mut self, previous: u32, next: u32) {
        let cursor = match self.peeked {
            Peeked::None | Peeked::End => return,
            Peeked::Ordinary => self.cur_ord,
            Peeked::Priority => self.cur_prio,
        };
        if cursor == previous {
            self.peeked_next = next;
        }
    }

    pub fn push(&mut self, msg: OwnedTerm, priority: bool) {
        debug_assert!(!msg.term.is_non_value());
        let i = self.alloc(msg);
        self.link_after_tail(priority, i);
        self.len += 1;
        if priority {
            self.prio_len += 1;
        }
    }

    #[inline]
    fn first_msg(nodes: &[ScanNode], cursor: &mut u32) -> Option<(Eterm, u32)> {
        while let Some(node) = nodes.get(*cursor as usize) {
            let term = node.term;
            if !term.is_non_value() {
                return Some((term, node.next));
            }
            // Markers are transparent: step the cursor past them.
            *cursor = node.next;
        }
        None
    }

    /// Returns the next unexamined message (priority sub-queue first).
    #[inline]
    pub fn peek(&mut self) -> Option<Eterm> {
        if self.prio_len != 0 {
            if let Some((term, next)) = Self::first_msg(&self.nodes, &mut self.cur_prio) {
                self.peeked = Peeked::Priority;
                self.peeked_next = next;
                self.examined = self.examined.wrapping_add(1);
                return Some(term);
            }
        }
        if let Some((term, next)) = Self::first_msg(&self.nodes, &mut self.cur_ord) {
            self.peeked = Peeked::Ordinary;
            self.peeked_next = next;
            self.examined = self.examined.wrapping_add(1);
            Some(term)
        } else {
            self.peeked = Peeked::End;
            None
        }
    }

    /// Marks the peeked message as examined (not matched).
    #[inline]
    pub fn advance(&mut self) {
        let cursor = match self.peeked {
            Peeked::None | Peeked::End => return,
            Peeked::Ordinary => &mut self.cur_ord,
            Peeked::Priority => &mut self.cur_prio,
        };
        *cursor = self.peeked_next;
        self.peeked = Peeked::None;
    }

    /// Removes the peeked message and resets the cursors (receive completed).
    pub fn remove(&mut self) -> Option<OwnedTerm> {
        let (idx, prio) = match self.peeked {
            Peeked::None | Peeked::End => return None,
            Peeked::Ordinary => (self.cur_ord, false),
            Peeked::Priority => (self.cur_prio, true),
        };
        let message = self.unlink(idx);
        self.len -= 1;
        if prio {
            self.prio_len -= 1;
        }
        self.reset();
        Some(message)
    }

    /// Resets the scan to the beginning (after a timeout or a completed receive).
    pub fn reset(&mut self) {
        self.cur_prio = self.nodes[PRIO_HEAD as usize].next;
        self.cur_ord = self.nodes[ORD_HEAD as usize].next;
        self.peeked = Peeked::None;
        self.waiting = None;
    }

    /// Re-examines the priority sub-queue from its start (keeps the ordinary cursor).
    pub fn reset_to_priority(&mut self) {
        self.cur_prio = self.nodes[PRIO_HEAD as usize].next;
        self.peeked = Peeked::None;
    }

    /// True when a message exists beyond the current cursors.
    pub fn has_unexamined(&self) -> bool {
        let (mut prio, mut ord) = (self.cur_prio, self.cur_ord);
        (self.prio_len != 0 && Self::first_msg(&self.nodes, &mut prio).is_some())
            || Self::first_msg(&self.nodes, &mut ord).is_some()
    }

    /// One poll of a wait, after its fetch: whether the wait begins here without a scan that found no
    /// more before it (a `receive` without clauses, or a wait after one that a message ended). What is
    /// in the queue now is old to it. Such a poll suspends, whatever is there.
    pub fn wait_begins(&mut self) -> bool {
        let begins = !matches!(self.peeked, Peeked::End) && self.waiting.is_none();
        if begins {
            self.waiting = Some(self.len);
        }
        begins
    }

    /// One poll of a wait that did not begin with it: whether a message ends it. Only one that came
    /// since the scan found no more, or since the wait began: those already there do not (OTP 29.1.2).
    pub fn wait_is_over(&mut self) -> bool {
        let over = self.wait_has_message();
        if over {
            if matches!(self.peeked, Peeked::End) {
                self.peeked = Peeked::None;
            }
            self.waiting = None;
        }
        over
    }

    /// Whether the wait the process is suspended in has a message that ends it ([`Self::wait_is_over`]).
    pub fn wait_has_message(&self) -> bool {
        match self.peeked {
            Peeked::End => self.has_unexamined(),
            _ => self.waiting.is_some_and(|len| self.len > len),
        }
    }

    /// Where the next `receive` looks (`rt_calls`), in messages, as nodes are the queue's own affair: how
    /// many of each lane (priority, ordinary) are before the cursors and before each marker, and the lane
    /// of the peeked message; and what a wait that is suspended counts from.
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn scan_position(&self) -> String {
        let before = |head: u32, stop: u32| {
            let next = |at: &u32| self.nodes.get(*at as usize).map(|node| node.next);
            let nodes: Vec<_> = std::iter::successors(Some(head), next).take_while(|&at| at != NIL).collect();
            let end = nodes.iter().position(|&at| at == stop).unwrap_or(nodes.len());
            assert!(end < nodes.len() || stop == NIL, "a cursor of one lane is in the other");
            nodes[..end].iter().filter(|&&at| !self.nodes[at as usize].term.is_non_value()).count()
        };
        let place = |prio, ord| (before(PRIO_HEAD, prio), before(ORD_HEAD, ord));
        let markers: Vec<_> = self.markers.iter().map(|m| (m.id, m.ref_id, place(m.prio, m.ord))).collect();
        let waiting = self.waiting.map(|len| format!("+{len}")).unwrap_or_default();
        let peeked = self.peeked as u32;
        format!("{:?} {peeked}{waiting} {markers:?} {}", place(self.cur_prio, self.cur_ord), self.next_marker)
    }

    /// The fragments of the messages in the queue (`rt_calls`).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn fragments(&self) -> impl Iterator<Item = &HeapFrag> {
        self.frags.iter()
    }

    // ---- receive markers (OTP 28/29 recv_marker_*) ----

    /// `recv_marker_reserve`: marks the current end of both queues; returns the marker id.
    pub fn marker_reserve(&mut self) -> u64 {
        if self.markers.len() == MARKER_SLOTS {
            let old = self.markers.remove(0);
            self.unlink(old.prio);
            self.unlink(old.ord);
        }
        let p = self.alloc(OwnedTerm::immediate(Eterm::THE_NON_VALUE));
        self.link_after_tail(true, p);
        let o = self.alloc(OwnedTerm::immediate(Eterm::THE_NON_VALUE));
        self.link_after_tail(false, o);
        let id = self.next_marker;
        self.next_marker += 1;
        self.markers.push(MarkerSlot {
            id,
            ref_id: 0,
            prio: p,
            ord: o,
        });
        id
    }

    /// `recv_marker_bind`: associates marker `id` with reference `ref_id`.
    pub fn marker_bind(&mut self, id: u64, ref_id: u64) {
        if let Some(m) = self.markers.iter_mut().find(|m| m.id == id) {
            m.ref_id = ref_id;
        }
    }

    /// `recv_marker_use`: starts the scan right after the marker bound to `ref_id`
    /// (messages before it cannot contain the reference). No-op if unknown.
    pub fn marker_use(&mut self, ref_id: u64) -> bool {
        if let Some(m) = self
            .markers
            .iter()
            .find(|m| m.ref_id == ref_id && ref_id != 0)
            .copied()
        {
            self.cur_prio = self.nodes[m.prio as usize].next;
            self.cur_ord = self.nodes[m.ord as usize].next;
            self.peeked = Peeked::None;
            true
        } else {
            false
        }
    }

    /// `recv_marker_clear`.
    pub fn marker_clear(&mut self, ref_id: u64) {
        if let Some(pos) = self.markers.iter().position(|m| m.ref_id == ref_id) {
            let m = self.markers.remove(pos);
            self.unlink(m.prio);
            self.unlink(m.ord);
        }
    }

    pub fn marker_count(&self) -> usize {
        self.markers.len()
    }

    /// The last of the messages there are, for a process that ends; only [`Self::clear`] may follow.
    /// If others paid for some of its places, the queue shrinks with them.
    pub(crate) fn take_exit_fragment(&mut self) -> Option<HeapFrag> {
        if self.frags.len() <= 2 {
            return None;
        }
        if self.is_empty() && !self.foreign {
            // SAFETY: unlink moves each received fragment out of its slot.
            // Receive markers never own fragments. With no live messages
            // only empty slots remain, so there are no destructors to run.
            // Foreign queues must still credit their owners as they shrink.
            unsafe { self.frags.set_len(2) };
            return None;
        }
        let frag = self.frags.pop()?;
        if self.foreign && self.frags.len() <= self.frags.capacity() / 2 {
            let bytes = self.slot_bytes();
            self.nodes.truncate(self.frags.len());
            self.nodes.shrink_to_fit();
            self.scan_nodes = self.nodes.as_mut_ptr();
            self.frags.shrink_to_fit();
            if let Some(places) = &self.places {
                places.change(0, self.slot_bytes() as i64 - bytes as i64);
            }
        }
        Some(frag)
    }

    /// Drains every message (process exit).
    pub fn clear(&mut self) {
        self.nodes.truncate(2);
        self.frags.truncate(2);
        self.nodes[0] = ScanNode::empty();
        self.nodes[1] = ScanNode::empty();
        self.frags[0] = HeapFrag::default();
        self.frags[1] = HeapFrag::default();
        self.scan_nodes = self.nodes.as_mut_ptr();
        self.free_head = NIL;
        self.prio_tail = PRIO_HEAD;
        self.ord_tail = ORD_HEAD;
        self.attached_prio = PRIO_HEAD;
        self.attached_ord = ORD_HEAD;
        self.reset_old_prefix();
        self.reset();
        self.len = 0;
        self.prio_len = 0;
        self.markers.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m(i: i64) -> OwnedTerm {
        OwnedTerm::immediate(Eterm::small(i))
    }

    #[test]
    fn scan_cursor_survives_marker_removal_and_append() {
        let mut q = MsgQueue::new();
        q.push(m(1), false);
        let marker = q.marker_reserve();
        q.marker_bind(marker, 17);
        q.push(m(2), false);
        assert_eq!(q.peek(), Some(Eterm::small(1)));
        q.advance();
        q.marker_clear(17);
        // The next append can reuse the cleared marker's slot.
        q.push(m(3), false);
        assert_eq!(q.peek(), Some(Eterm::small(2)));
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(3)));
        q.advance();
        assert_eq!(q.peek(), None);
        q.push(m(4), false);
        q.push(m(5), true);
        assert_eq!(q.peek(), Some(Eterm::small(5)));
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(4)));
    }

    /// What ends a wait: a message that came since the scan found no more, else since the wait began.
    #[test]
    fn a_wait_is_over_when_a_message_came_since() {
        // As `recv_wait_body`: the poll a wait begins with never ends it.
        let poll = |q: &mut MsgQueue| !q.wait_begins() && q.wait_is_over();
        for priority in [false, true] {
            let mut q = MsgQueue::new();
            // No scan before it: what is there does not count, however often it is polled.
            q.push(m(1), priority);
            assert!(!poll(&mut q) && !poll(&mut q));
            q.push(m(2), priority);
            q.push(m(3), priority);
            // Two that came end one wait; the next begins anew.
            assert!(poll(&mut q) && !poll(&mut q));
            q.reset();
            for i in 1..4 {
                assert_eq!(q.peek(), Some(m(i).term));
                q.advance();
            }
            // One that comes between the end of the scan and the wait counts.
            assert_eq!(q.peek(), None);
            q.push(m(4), priority);
            assert!(poll(&mut q));
            assert_eq!(q.peek(), Some(m(4).term));
            q.advance();
            assert_eq!(q.peek(), None);
            assert!(!poll(&mut q));
            // `loop_rec_end` with no message peeked is nothing.
            q.advance();
            q.push(m(5), priority);
            assert!(poll(&mut q));
            // Not one that was peeked and is there still.
            assert_eq!(q.peek(), Some(m(5).term));
            assert!(!poll(&mut q));
        }
    }

    #[test]
    fn peeked_lane_survives_marker_changes_and_priority_arrival() {
        let mut q = MsgQueue::new();
        q.push(m(1), false);
        assert_eq!(q.peek(), Some(Eterm::small(1)));
        let marker = q.marker_reserve();
        q.marker_bind(marker, 17);
        q.marker_clear(17);
        q.push(m(2), false);
        q.push(m(3), true);
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(3)));
        q.push(m(4), true);
        assert_eq!(q.peek(), Some(Eterm::small(3)));
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(4)));
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(2)));
        q.reset_to_priority();
        assert!(q.remove().is_none());
        assert_eq!(q.peek(), Some(Eterm::small(3)));
    }

    #[test]
    fn selective_receive_and_priority() {
        let mut q = MsgQueue::new();
        for i in 0..5 {
            q.push(m(i), false);
        }
        // Skip 0,1 then take 2.
        assert_eq!(q.peek(), Some(Eterm::small(0)));
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(1)));
        q.advance();
        assert_eq!(q.peek(), Some(Eterm::small(2)));
        assert_eq!(q.remove().unwrap().term, Eterm::small(2));
        // Priority bypasses.
        q.push(m(100), true);
        assert_eq!(q.peek(), Some(Eterm::small(100)));
        q.remove();
        assert_eq!(q.peek(), Some(Eterm::small(0)));
        assert_eq!(q.len(), 4);
    }

    #[test]
    fn empty_list_messages_remain_visible_across_markers() {
        let mut q = MsgQueue::new();
        q.push(OwnedTerm::immediate(Eterm::NIL), false);
        let marker = q.marker_reserve();
        q.marker_bind(marker, 42);
        q.push(OwnedTerm::immediate(Eterm::NIL), true);

        assert!(q.marker_use(42));
        assert_eq!(q.peek(), Some(Eterm::NIL));
        q.advance();
        assert_eq!(q.peek(), None);

        q.reset();
        assert_eq!(q.peek(), Some(Eterm::NIL));
        assert_eq!(q.remove().map(|msg| msg.term), Some(Eterm::NIL));
        assert_eq!(q.peek(), Some(Eterm::NIL));
        assert_eq!(q.remove().map(|msg| msg.term), Some(Eterm::NIL));
        assert_eq!(q.peek(), None);
        q.marker_clear(42);
        q.push(m(7), false);
        assert_eq!(q.peek(), Some(Eterm::small(7)));
    }

    #[test]
    fn new_messages_continue_scan_and_markers() {
        let mut q = MsgQueue::new();
        for i in 0..3 {
            q.push(m(i), false);
        }
        while q.peek().is_some() {
            q.advance();
        }
        q.push(m(7), false);
        assert_eq!(
            q.peek(),
            Some(Eterm::small(7)),
            "scan resumes at new arrivals"
        );
        q.reset();
        let mk = q.marker_reserve();
        q.marker_bind(mk, 42);
        q.push(m(8), false);
        q.reset();
        assert!(q.marker_use(42));
        assert_eq!(
            q.peek(),
            Some(Eterm::small(8)),
            "marker skips older messages"
        );
        q.remove();
        q.marker_clear(42);
        assert_eq!(q.marker_count(), 0);
        assert_eq!(q.peek(), Some(Eterm::small(0)));
    }

    #[test]
    fn exit_skips_vacant_slots_but_keeps_live_fragments() {
        let message = || OwnedTerm::build(|frag| crate::heap::make_tuple(frag, &[Eterm::small(7)]));
        let mut q = MsgQueue::new();
        for priority in [true, false] {
            q.push(message(), priority);
            q.marker_reserve();
            assert!(q.peek().is_some());
            assert!(!q.remove().unwrap().frag.is_empty());
        }
        assert!(q.is_empty());
        assert!(q.frags.len() > 2);
        assert!(q.take_exit_fragment().is_none());
        assert_eq!(q.frags.len(), 2);
        q.clear();
        q.push(message(), false);
        q.push(message(), true);
        assert!(q.peek().is_some());
        assert!(q.remove().is_some());
        assert!(q.take_exit_fragment().unwrap().is_empty());
        assert!(!q.take_exit_fragment().unwrap().is_empty());
        assert!(q.take_exit_fragment().is_none());
        q.clear();
    }

    #[test]
    fn pending_fragments_follow_marker_and_queue_changes() {
        fn message(id: i64) -> OwnedTerm {
            OwnedTerm::build(|frag| crate::heap::make_tuple(frag, &[Eterm::small(id)]))
        }
        let mut queue = MsgQueue::new();
        let mut heap = Vec::new();
        queue.push(message(1), false);
        let marker = queue.marker_reserve();
        queue.marker_bind(marker, 1);
        queue.push(message(2), true);
        queue.take_pending_fragments(|frag| heap.push(frag));
        assert_eq!(heap.len(), 2);
        assert!(heap.iter().all(|frag| !frag.is_empty()));

        queue.marker_clear(1);
        assert!(queue.peek().is_some());
        assert!(queue.remove().is_some());
        queue.push(message(3), true);
        queue.push(message(4), false);
        queue.take_pending_fragments(|frag| heap.push(frag));
        assert_eq!(heap.len(), 4);
        assert!(heap.iter().all(|frag| !frag.is_empty()));

        queue.set_data(MessageQueueData::OffHeap);
        drop(heap);
        queue.set_data(MessageQueueData::OnHeap);
        let mut heap = Vec::new();
        queue.take_pending_fragments(|frag| heap.push(frag));
        assert_eq!(heap.len(), 3);
        assert!(heap.iter().all(|frag| !frag.is_empty()));

        queue.clear();
        queue.push(message(5), true);
        queue.take_pending_fragments(|frag| heap.push(frag));
        assert_eq!(heap.len(), 4);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn mpsc_preserves_per_sender_order() {
        let q = std::sync::Arc::new(SignalQueue::new());
        let hs: Vec<_> = (0..4)
            .map(|t| {
                let q = q.clone();
                std::thread::spawn(move || {
                    for i in 0..1000 {
                        q.push(Signal::Msg(OwnedTerm::immediate(Eterm::small(
                            t * 10000 + i,
                        ))));
                    }
                })
            })
            .collect();
        let mut got = Vec::new();
        while got.len() < 4000 {
            for s in q.take_all() {
                if let Signal::Msg(m) = s {
                    got.push(m.term.small_value());
                }
            }
        }
        for h in hs {
            h.join().unwrap();
        }
        for t in 0..4 {
            let seq: Vec<i64> = got.iter().copied().filter(|v| v / 10000 == t).collect();
            assert!(seq.windows(2).all(|w| w[0] < w[1]));
            assert_eq!(seq.len(), 1000);
        }
    }

    #[test]
    fn drain_all_preserves_order_and_allows_reentrant_push() {
        let q = SignalQueue::new();
        for i in 0..100 {
            q.push(Signal::Msg(m(i)));
        }
        let mut first = Vec::new();
        let n = q.drain_all(|s| {
            if let Signal::Msg(msg) = s {
                let v = msg.term.small_value();
                first.push(v);
                if v % 10 == 0 {
                    q.push(Signal::Msg(m(1000 + v)));
                }
            }
        });
        assert_eq!(n, 100);
        assert_eq!(first, (0..100).collect::<Vec<_>>());
        assert_eq!(q.approx_len(), 10);

        let mut second = Vec::new();
        let n2 = q.drain_all(|s| {
            if let Signal::Msg(msg) = s {
                second.push(msg.term.small_value());
            }
        });
        assert_eq!(n2, 10);
        assert_eq!(
            second,
            (0..10).map(|k| 1000 + k * 10).collect::<Vec<_>>()
        );
        assert!(q.is_empty());
        assert_eq!(q.approx_len(), 0);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn node_depot_batches_cross_thread_reuse_and_bounds_capacity() {
        let depot = NodeDepot {
            nodes: Mutex::new(Vec::new()),
            len: AtomicUsize::new(0),
        };
        let layout = Layout::new::<Node>();
        let total = NODE_DEPOT_MAX + 64;

        let sent_addrs: std::collections::HashSet<usize> = std::thread::scope(|s| {
            let t1 = s.spawn(|| {
                let batch: Vec<*mut Node> = (0..total)
                    .map(|_| unsafe {
                        let p = System.alloc(layout) as *mut Node;
                        assert!(!p.is_null());
                        p
                    })
                    .collect();
                let addrs: std::collections::HashSet<usize> =
                    batch.iter().map(|&p| p as usize).collect();
                assert_eq!(addrs.len(), total);
                // Overflow beyond NODE_DEPOT_MAX (64 nodes) must be freed outside the lock.
                depot.put_batch(batch.into_iter());
                assert_eq!(depot.len.load(Ordering::Relaxed), NODE_DEPOT_MAX);
                addrs
            });
            t1.join().unwrap()
        });

        // A separate thread drains the bounded depot via batched refills and verifies
        // every returned pointer is distinct and came from the producer thread.
        std::thread::scope(|s| {
            let t2 = s.spawn(|| {
                let mut seen = std::collections::HashSet::with_capacity(NODE_DEPOT_MAX);
                let mut pool = NodePool { nodes: Vec::new(), taken: 0 };
                let mut batches = 0usize;
                while let Some(first) = depot.refill(&mut pool) {
                    batches += 1;
                    assert!(pool.nodes.len() <= NODE_POOL_MAX / 2);
                    assert!(sent_addrs.contains(&(first as usize)));
                    assert!(seen.insert(first as usize));
                    unsafe { System.dealloc(first.cast(), layout) };
                    for p in pool.nodes.drain(..) {
                        assert!(sent_addrs.contains(&(p as usize)));
                        assert!(seen.insert(p as usize));
                        unsafe { System.dealloc(p.cast(), layout) };
                    }
                }
                assert!(batches > 1);
                assert_eq!(seen.len(), NODE_DEPOT_MAX);
                assert_eq!(pool.taken, NODE_DEPOT_MAX as isize);
                assert_eq!(depot.len.load(Ordering::Relaxed), 0);
            });
            t2.join().unwrap();
        });
    }
}
