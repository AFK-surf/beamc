//! Per-process isolated execution context.
//!
//! [`ProcessCtx`] is the frozen, codegen-visible prefix (offsets asserted against
//! `beamc_core::abi`). [`Process`] embeds it at offset 0 and appends the asm-visible
//! extension (switch stack pointer, yield reason, callee-saved spill area, stack bounds)
//! followed by Rust-only state. A `*mut ProcessCtx` handed to compiled code is therefore
//! also a `*mut Process` and a `*const ProcCell` (all at the same address).
//!
//! Memory per process: young heap (bump-allocated upward from `ctx.heap_top` to
//! `ctx.heap_limit`), old heap (promoted survivors), off-heap fragments (received messages,
//! BIF overflow), MSO list of refc-binary/resource handles, and a native stack growing
//! downward from a lazily committed reservation (logical limit starts at 2 KiB).

use crate::asm_ctx::Stack;
use crate::heap::{Block, HeapFrag, OwnedTerm, TermAlloc};
use crate::mailbox::{MsgQueue, SignalQueue};
use crate::scope;
use crate::term::Eterm;
use beamc_core::abi;
use core::cell::UnsafeCell;
use core::mem::offset_of;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::abi_slot::{self, AbiPtr, AbiSlot, AbiUsize};

pub(crate) mod proc_dict;
pub use proc_dict::ProcDict;

#[repr(C)]
pub struct ProcessCtx {
    pub heap_top: AbiPtr<u64>,
    pub heap_limit: AbiPtr<u64>,
    pub stack_limit: AbiPtr<u64>,
    pub sched_os_sp: AbiPtr<u8>,
    pub reds_left: i64,
    pub pid: u64,
    pub exc_class: u64,
    pub exc_reason: u64,
    pub exc_trace: u64,
    pub catch_sp: AbiPtr<u8>,
    pub saved_pc: AbiUsize,
    pub saved_sp: AbiUsize,
    pub scheduler_ptr: AbiPtr<u8>,
    pub x_regs: [u64; abi::CTX_X_REG_COUNT],
    /// `x[16..256]` overflow registers (F2). Native targets use the lazily
    /// committed bottom of the stack reservation. Wasm allocates this bank on
    /// its first use through `beamrt_ensure_x_extra`. Once present, register
    /// `i >= 16` is addressed as `[ctx.x_extra + 8 * (i - 16)]`.
    pub x_extra: AbiPtr<u64>,
}

impl ProcessCtx {
    abi_slot::accessors! {
        heap_top, set_heap_top: *mut u64;
        heap_limit, set_heap_limit: *mut u64;
        stack_limit, set_stack_limit: *mut u64;
        saved_pc, set_saved_pc: usize;
        saved_sp, set_saved_sp: usize;
        scheduler_ptr, set_scheduler_ptr: *mut u8;
    }

    #[inline(always)]
    pub(crate) fn x_extra(&self) -> *mut u64 {
        abi_slot::unpack(&self.x_extra)
    }

    #[inline(always)]
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn sched_os_sp(&self) -> *mut u8 {
        abi_slot::unpack(&self.sched_os_sp)
    }

    #[inline(always)]
    pub(crate) fn set_catch_sp(&mut self, value: *mut u8) {
        self.catch_sp = abi_slot::pack(value);
    }
}

// Compile-time verification that `ProcessCtx` matches `beamc_core::abi` byte-for-byte.
const _: () = {
    assert!(offset_of!(ProcessCtx, heap_top) == abi::CTX_OFF_HEAP_TOP as usize);
    assert!(offset_of!(ProcessCtx, heap_limit) == abi::CTX_OFF_HEAP_LIMIT as usize);
    assert!(offset_of!(ProcessCtx, stack_limit) == abi::CTX_OFF_STACK_LIMIT as usize);
    assert!(offset_of!(ProcessCtx, sched_os_sp) == abi::CTX_OFF_SCHED_OS_SP as usize);
    assert!(offset_of!(ProcessCtx, reds_left) == abi::CTX_OFF_REDS_LEFT as usize);
    assert!(offset_of!(ProcessCtx, pid) == abi::CTX_OFF_PID as usize);
    assert!(offset_of!(ProcessCtx, exc_class) == abi::CTX_OFF_EXC_CLASS as usize);
    assert!(offset_of!(ProcessCtx, exc_reason) == abi::CTX_OFF_EXC_REASON as usize);
    assert!(offset_of!(ProcessCtx, exc_trace) == abi::CTX_OFF_EXC_TRACE as usize);
    assert!(offset_of!(ProcessCtx, catch_sp) == abi::CTX_OFF_CATCH_SP as usize);
    assert!(offset_of!(ProcessCtx, saved_pc) == abi::CTX_OFF_SAVED_PC as usize);
    assert!(offset_of!(ProcessCtx, saved_sp) == abi::CTX_OFF_SAVED_SP as usize);
    assert!(offset_of!(ProcessCtx, scheduler_ptr) == abi::CTX_OFF_SCHEDULER_PTR as usize);
    assert!(offset_of!(ProcessCtx, x_regs) == abi::CTX_OFF_X_REGS as usize);
    assert!(offset_of!(ProcessCtx, x_extra) == abi::CTX_OFF_X_EXTRA as usize);
    assert!(core::mem::size_of::<ProcessCtx>() == abi::CTX_SIZE_BYTES);
    // The extension must start right after the frozen prefix and `Process` must start with it.
    assert!(offset_of!(Process, ctx) == 0);
    assert!(OFF_SWITCH_SP == abi::CTX_SIZE_BYTES);
    assert!(OFF_CS_REGS.is_multiple_of(16));
    assert!(offset_of!(ProcCell, p) == 0);
};

// Yield reasons (`Process::yield_reason`).
pub const Y_NONE: u64 = 0;
pub const Y_YIELD: u64 = 1;
pub const Y_WAIT: u64 = 2;
pub const Y_EXIT: u64 = 3;
pub const Y_DIRTY: u64 = 4;
pub const Y_DIRTY_DONE: u64 = 5;
pub const Y_HIBERNATE: u64 = 6;

// asm-visible extension offsets.
pub const OFF_SWITCH_SP: usize = offset_of!(Process, switch_sp);
pub const OFF_YIELD_REASON: usize = offset_of!(Process, yield_reason);
pub const OFF_RET_VAL: usize = offset_of!(Process, ret_val);
const _: () = assert!(
    core::mem::offset_of!(Process, nif_modules)
        == beamc_core::abi_names::nif::NIF_MODULES_PTR as usize
);
pub const OFF_STACK_LO: usize = offset_of!(Process, stack_lo);
pub const OFF_STACK_HI: usize = offset_of!(Process, stack_hi);
pub const OFF_CS_REGS: usize = offset_of!(Process, cs_regs);
pub const OFF_RESUME_FN: usize = offset_of!(Process, resume_fn);
pub const OFF_RESUME_ARGS: usize = offset_of!(Process, resume_args);

pub(crate) const NO_PENDING_EXIT: u8 = 0;

/// Fixed discriminant for the receive thunk's process-local exit check.
#[repr(u8)]
pub enum PendingExit {
    None = NO_PENDING_EXIT,
    Some(OwnedTerm),
}

impl PendingExit {
    #[inline]
    pub fn is_none(&self) -> bool {
        matches!(self, Self::None)
    }

    #[inline]
    pub fn is_some(&self) -> bool {
        !self.is_none()
    }

    pub fn take(&mut self) -> Option<OwnedTerm> {
        match core::mem::replace(self, Self::None) {
            Self::None => None,
            Self::Some(reason) => Some(reason),
        }
    }
}

/// Process scheduling priority.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Priority {
    Max = 0,
    High = 1,
    Normal = 2,
    Low = 3,
}

impl Priority {
    /// The priority in `v`, a value of `Shared::priority`.
    pub fn from_u8(v: u8) -> Priority {
        match v % crate::scope::PRIORITIES as u8 {
            0 => Priority::Max,
            1 => Priority::High,
            3 => Priority::Low,
            _ => Priority::Normal,
        }
    }
    pub fn atom(self) -> Eterm {
        match self {
            Priority::Max => crate::atom!("max"),
            Priority::High => crate::atom!("high"),
            Priority::Normal => crate::atom!("normal"),
            Priority::Low => crate::atom!("low"),
        }
    }
    pub fn from_atom(t: Eterm) -> Option<Priority> {
        [
            Priority::Max,
            Priority::High,
            Priority::Normal,
            Priority::Low,
        ]
        .into_iter()
        .find(|p| p.atom() == t)
    }
}

// Process states (`Shared::state`).
pub const ST_RUNNABLE: u32 = 0;
pub const ST_RUNNING: u32 = 1;
pub const ST_WAITING: u32 = 2;
pub const ST_EXITED: u32 = 3;
pub const ST_DIRTY_RUNNING: u32 = 4;
/// Runnable for idle collection only. Keep an outstanding receive intact.
pub(crate) const ST_IDLE_GC: u32 = 5;

/// OTP's heap size progression (words), Fibonacci-like then +20%.
const SIZES: [usize; 23] = [
    233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393,
    196418, 317811, 514229, 832040, 1346269, 2178309, 3524578, 5702887, 9227465,
];

/// Ladder sizes below the large-block threshold (`heap::POOL_MIN_WORDS`, 16 Ki words).
pub(crate) const SMALL_LADDER_SIZES: usize = 9;
/// Largest heap-ladder size served by the small-block pool (below `heap::POOL_MIN_WORDS`).
pub(crate) const SMALL_LADDER_MAX_WORDS: usize = SIZES[SMALL_LADDER_SIZES - 1];
const _: () =
    assert!(SIZES[SMALL_LADDER_SIZES - 1] < 16 * 1024 && SIZES[SMALL_LADDER_SIZES] >= 16 * 1024);
/// Largest heap-ladder size served by the per-scheduler local large-block pool
/// (`<= heap::LOCAL_MAX_BLOCK_WORDS`).
pub(crate) const LOCAL_LADDER_MAX_WORDS: usize = SIZES[13];
const _: () = assert!(
    LOCAL_LADDER_MAX_WORDS <= crate::heap::LOCAL_MAX_BLOCK_WORDS
        && SIZES[14] > crate::heap::LOCAL_MAX_BLOCK_WORDS
);

/// Position of `words` on the heap-size ladder.
pub(crate) fn ladder_index(words: usize) -> Option<usize> {
    SIZES.binary_search(&words).ok()
}

/// Is `words` one of the heap sizes of [`next_heap_size`]'s ladder (below its open end)?
#[inline]
pub fn is_ladder_size(words: usize) -> bool {
    words >= SIZES[0] && words <= SIZES[SIZES.len() - 1] && SIZES.binary_search(&words).is_ok()
}

/// The heap size one step below `size` on the same ladder as [`next_heap_size`] (the
/// smallest size for anything at or below it).
pub fn prev_heap_size(size: usize) -> usize {
    let mut prev = SIZES[0];
    for s in SIZES {
        if s >= size {
            return prev;
        }
        prev = s;
    }
    prev
}

pub fn next_heap_size(need: usize) -> usize {
    for s in SIZES {
        if s >= need {
            return s;
        }
    }
    let mut s = SIZES[SIZES.len() - 1];
    while s < need {
        s = s.saturating_add(s / 5);
    }
    s
}

/// Checks that the rounded minimum can be represented as an allocation size.
pub(crate) fn min_heap_floor(words: usize) -> Option<usize> {
    let words = next_heap_size(words);
    core::alloc::Layout::array::<u64>(words).ok()?;
    Some(words)
}

/// The budget after a collection measured `live` binary words under budget `limit`: grow
/// to 1.5 × `live` above three quarters, halve below a quarter, keep otherwise (OTP
/// `do_next_vheap_size`, with this runtime's growth factor), never below `min`.
fn next_vheap_limit(live: usize, limit: usize, min: usize) -> usize {
    if live < limit / 4 {
        (limit / 2).max(min)
    } else if live > limit - limit / 4 {
        // Keep headroom above the surviving binaries to amortize collections.
        live.saturating_add(live / 2).max(min)
    } else {
        limit
    }
}

/// Default `min_heap_size` (words), as in OTP.
pub const MIN_HEAP_SIZE: usize = 233;
pub(crate) const MIN_BIN_VHEAP_SIZE: usize = 46_422;

/// OTP rounds the configured minimum to its virtual heap size ladder. The
/// runtime's block allocator uses its own size classes for actual heap blocks.
pub(crate) fn binary_heap_floor(words: usize) -> usize {
    let words = words.max(MIN_BIN_VHEAP_SIZE);
    let (mut prev, mut size) = (12, 38);
    for _ in 2..23 {
        if size >= words {
            return size;
        }
        (prev, size) = (size, size + prev + 1);
    }
    while size < words {
        size = size.saturating_add(size / 5);
    }
    size
}

/// Largest young heap the allocation-rate adaptation grows to (words, 224 KiB; a heap
/// sized by live data, `2 * last_live + need`, is not capped).
pub const YOUNG_ADAPT_MAX: usize = 28657;
/// A process collecting this many times within one scheduling slice allocates faster than
/// its young heap can amortise the fixed cost of a collection: its young target grows.
pub const YOUNG_GROW_GCS_PER_SLICE: u32 = 2;

/// Generational per-process heap.
pub struct ProcHeap {
    pub young: Block,
    /// Address below which young objects have survived one GC (promoted on the next minor).
    pub high_water: usize,
    pub old: Option<Block>,
    pub old_top: usize,
    /// Fragments attached to the process (received messages).
    pub frags: HeapFrag,
    /// Overflow allocations made by BIFs while the young heap was full.
    pub overflow: HeapFrag,
    /// GC survivors that did not fit the new young block (promoted on the next minor GC).
    pub survivors: Vec<HeapFrag>,
    /// Live words after the previous GC (drives heap sizing).
    pub last_live: usize,
    pub frag_words: usize,
    pub(crate) frag_chunks: usize,
    /// Refc-binary / resource objects owned by the heap (young, old or attached fragments).
    pub mso: Vec<*mut u64>,
    pub(crate) min_bin_vheap_size: usize,
    /// Binary words of the young generation: charged as binaries are created or received,
    /// reset to what a collection found live in the young generation (OTP `bin_vheap`).
    bin_vheap_words: usize,
    /// The young budget (OTP `bin_vheap_sz`): over it, the process collects.
    bin_vheap_limit: usize,
    /// The old generation's budget (OTP `bin_old_vheap_sz`). Over it, the next collection is
    /// a major. Only a major, which sweeps the old generation, resizes it, from the binaries
    /// it found live: promotions counted by minors were never checked for liveness, so they
    /// cannot raise a budget (`erl_gc.c`: `bin_old_vheap_sz` changes only on fullsweep).
    old_bin_vheap_limit: usize,
    pub minor_since_major: u32,
    pub fullsweep_after: u32,
    pub min_heap: usize,
    pub gc_count: u64,
    pub words_reclaimed: u64,
    /// Young heap size the allocation-rate adaptation asks for (`min_heap` ..=
    /// `YOUNG_ADAPT_MAX`, see `gc::adapt_young_target`).
    pub young_target: usize,
    /// `Process::context_switches` of the slice the last GC ran in, and the number of GCs
    /// in that slice so far.
    pub gc_slice: u64,
    pub slice_gcs: u32,
    /// Scratch from-space range list reused by every collection (no allocation per GC).
    pub gc_from: Vec<(usize, usize, bool)>,
    /// Stack match-state fixups, filled and drained by the collector.
    pub(crate) gc_rebase: Vec<(usize, u64, u64)>,
    /// Refc-binary / resource objects promoted into `old` (untouched by minor GC).
    pub old_mso: Vec<*mut u64>,
    /// Sum of `offheap_binary_words` across `old_mso` (cached for O(1) minor GC accounting).
    pub old_bin_vheap_words: usize,
}

impl ProcHeap {
    /// Words allocated in the old generation (live or not until the next fullsweep).
    pub(crate) fn old_used_words(&self) -> usize {
        self.old
            .as_ref()
            .map_or(0, |b| (self.old_top - b.start() as usize) / 8)
    }

    #[inline]
    pub(crate) fn charge_bin_vheap_words(&mut self, words: usize) {
        self.bin_vheap_words = self.bin_vheap_words.saturating_add(words);
    }

    #[inline]
    pub(crate) fn attach_frag(&mut self, frag: HeapFrag) {
        if frag.is_empty() {
            return;
        }
        let mut charged_words = 0usize;
        let (added_words, added_chunks) =
            self.frags.absorb_into_proc(frag, &mut self.mso, |obj| {
                let words = unsafe { crate::heap::offheap_binary_words(obj) };
                charged_words = charged_words.saturating_add(words);
                let obj = Eterm::make_boxed(obj);
                if obj.resource_ref().is_some() {
                    crate::scope::received(obj);
                }
            });
        if charged_words != 0 {
            self.bin_vheap_words = self.bin_vheap_words.saturating_add(charged_words);
        }
        self.frag_words += added_words;
        self.frag_chunks += added_chunks;
    }

    pub fn new(min_heap: usize) -> Self {
        let young = Block::new(min_heap);
        let hw = young.start() as usize;
        ProcHeap {
            young,
            high_water: hw,
            old: None,
            old_top: 0,
            frags: HeapFrag::new(),
            overflow: HeapFrag::new(),
            survivors: Vec::new(),
            last_live: 0,
            frag_words: 0,
            frag_chunks: 0,
            mso: Vec::new(),
            min_bin_vheap_size: MIN_BIN_VHEAP_SIZE,
            bin_vheap_words: 0,
            bin_vheap_limit: MIN_BIN_VHEAP_SIZE,
            old_bin_vheap_limit: MIN_BIN_VHEAP_SIZE,
            minor_since_major: 0,
            fullsweep_after: 65535,
            min_heap,
            gc_count: 0,
            words_reclaimed: 0,
            young_target: min_heap,
            gc_slice: 0,
            slice_gcs: 0,
            gc_from: Vec::new(),
            gc_rebase: Vec::new(),
            old_mso: Vec::new(),
            old_bin_vheap_words: 0,
        }
    }

    pub(crate) fn set_binary_heap_floor(&mut self, min: usize) -> usize {
        let old = std::mem::replace(&mut self.min_bin_vheap_size, min);
        let floor = |limit: usize| if limit == old { min } else { limit.max(min) };
        self.bin_vheap_limit = floor(self.bin_vheap_limit);
        self.old_bin_vheap_limit = floor(self.old_bin_vheap_limit);
        old
    }

    fn charge_binary(&mut self, obj: *mut u64) {
        let words = unsafe { crate::heap::offheap_binary_words(obj) };
        self.bin_vheap_words = self.bin_vheap_words.saturating_add(words);
    }

    /// `(young binary words, young budget, old binary words, old budget)`: OTP's
    /// `bin_vheap_size`, `bin_vheap_block_size`, `bin_old_vheap_size` and
    /// `bin_old_vheap_block_size` (`process_info(P, garbage_collection_info)`).
    pub(crate) fn binary_heap_state(&self) -> (usize, usize, usize, usize) {
        (self.bin_vheap_words, self.bin_vheap_limit, self.old_bin_vheap_words, self.old_bin_vheap_limit)
    }

    /// Binary words of both generations.
    pub(crate) fn binary_words(&self) -> usize {
        self.bin_vheap_words.saturating_add(self.old_bin_vheap_words)
    }

    /// A collection is due: the young binaries are over their budget, or the old ones over
    /// theirs (OTP: either overflow forces a GC).
    pub(crate) fn binary_gc_due(&self) -> bool {
        self.bin_vheap_words > self.bin_vheap_limit || self.old_binary_full()
    }

    /// The old generation's binaries are over their budget: the next collection must sweep
    /// the old generation (OTP `erl_gc.c`: a minor only while `bin_old_vheap_sz >
    /// bin_old_vheap`).
    pub(crate) fn old_binary_full(&self) -> bool {
        self.old_bin_vheap_words > self.old_bin_vheap_limit
    }

    /// After a collection: `young_live` binary words were found live in the young
    /// generation. A major (`swept_old`) also measured the old generation, so only then is
    /// the old budget resized, from that measurement (`young_live`: a major leaves every
    /// survivor's binary in the young set).
    pub(crate) fn resize_binary_heap(&mut self, young_live: usize, swept_old: bool) {
        self.bin_vheap_words = young_live;
        self.bin_vheap_limit = next_vheap_limit(young_live, self.bin_vheap_limit, self.min_bin_vheap_size);
        if swept_old {
            self.old_bin_vheap_limit =
                next_vheap_limit(young_live, self.old_bin_vheap_limit, self.min_bin_vheap_size);
        }
    }
    /// Releases every off-heap reference (process exit). Memory blocks are freed on drop.
    pub fn release_all(&mut self) {
        for &o in &self.mso {
            unsafe { crate::heap::release_offheap_obj(o) };
        }
        self.mso.clear();
        for &o in &self.old_mso {
            unsafe { crate::heap::release_offheap_obj(o) };
        }
        self.old_mso.clear();
        self.old_bin_vheap_words = 0;
        self.bin_vheap_words = 0;
        self.frags = HeapFrag::new();
        self.frag_words = 0;
        self.frag_chunks = 0;
        self.survivors.clear();
        self.overflow = HeapFrag::new();
        if let Some(old) = self.old.take() {
            old.drop_large_now();
        }
    }
}

impl Drop for ProcHeap {
    fn drop(&mut self) {
        self.release_all();
        self.young.release_large_in_place();
    }
}

/// How the process starts.
pub enum Entry {
    /// Compiled boxed entry with arguments in the x registers. Native entries take
    /// a context and return a term. Wasm x-entries also take a linear-memory SP and
    /// return an execution status to the driver.
    Compiled(usize),
    /// Stackful closures are exclusively a test harness.
    #[cfg(any(test, feature = "test-process"))]
    Rust(Option<Box<RustBody>>),
    #[cfg(not(target_arch = "wasm32"))]
    #[doc(hidden)]
    Port(Option<Box<crate::dist::control::Receiver>>),
    #[doc(hidden)]
    UserIo(Option<Box<crate::stdio::UserIo>>),
    /// The process that runs those of a scope.
    #[doc(hidden)]
    Scope(Option<Box<crate::scope::Runner>>),
    #[cfg(target_arch = "wasm32")]
    #[doc(hidden)]
    Boot(Option<Box<crate::exports::Boot>>),
}

#[cfg(any(test, feature = "test-process"))]
impl Entry {
    // Keep the fat closure pointer out of the enum. The probe reads Process
    // using the layout of a separately built runtime without test features.
    pub(crate) fn rust(body: RustBody) -> Self {
        Self::Rust(Some(Box::new(body)))
    }
}

/// A Rust-native process body.
#[cfg(any(test, feature = "test-process"))]
pub type RustBody = Box<dyn FnOnce(&mut Proc) + Send + 'static>;

/// Whether two link peers are the same: local pids and ports compare as words; a process of
/// another node is a boxed term, wherever it was copied to.
fn same_peer(a: Eterm, b: Eterm) -> bool {
    a == b || (a.is_boxed() && b.is_boxed() && crate::term::eq_exact(a, b))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MonEntry {
    /// This process monitors `target` (we created `ref_id`).
    Out {
        ref_id: u64,
        target: Eterm,
        /// Atom id when the object of DOWN is a local registered name.
        registered_name: Option<u32>,
        /// Held on the watcher's heap, like a boxed target.
        tag: Eterm,
        priority: bool,
    },
    /// `watcher` monitors this process.
    In {
        ref_id: u64,
        watcher: Eterm,
        priority: bool,
    },
}

impl MonEntry {
    #[inline]
    fn out_ref(&self) -> Option<u64> {
        match *self {
            MonEntry::Out { ref_id, .. } => Some(ref_id),
            MonEntry::In { .. } => None,
        }
    }
}

/// A process's monitors. Short lists are scanned; a long list keeps an index
/// from each outgoing monitor's reference to its slot, so removing monitors
/// one `'DOWN'` at a time stays linear in their number overall.
#[derive(Default)]
pub struct MonitorList {
    entries: Vec<MonEntry>,
    // Boxed: most processes never index, and `Process` stays one word larger.
    #[allow(clippy::box_collection)]
    out_index: Option<Box<std::collections::HashMap<u64, u32>>>,
}

impl MonitorList {
    /// Lists at least this long index their outgoing monitors on lookup.
    const INDEX_FROM: usize = 64;

    pub fn push(&mut self, entry: MonEntry) {
        // (Without room for a larger index the scope ends.)
        self.out_index.take_if(|index| !scope::has_place(index));
        if let (Some(index), Some(rid)) = (&mut self.out_index, entry.out_ref()) {
            index.insert(rid, self.entries.len() as u32);
        }
        scope::keep(&mut self.entries, entry);
    }

    pub fn pop(&mut self) -> Option<MonEntry> {
        let entry = self.entries.pop()?;
        if let (Some(index), Some(rid)) = (&mut self.out_index, entry.out_ref()) {
            index.remove(&rid);
        }
        Some(entry)
    }

    fn out_position(&mut self, rid: u64) -> Option<usize> {
        let len = self.entries.len();
        if self.out_index.is_none() && len >= Self::INDEX_FROM && scope::has_room_for::<(u64, u32)>(2 * len) {
            let index = self
                .entries
                .iter()
                .enumerate()
                .filter_map(|(i, m)| Some((m.out_ref()?, i as u32)))
                .collect();
            self.out_index = Some(Box::new(index));
        }
        match &self.out_index {
            Some(index) => index.get(&rid).map(|&i| i as usize),
            None => self.entries.iter().position(|m| m.out_ref() == Some(rid)),
        }
    }

    /// Removes outgoing monitor `rid`, not preserving the order of the rest.
    pub fn remove_out(&mut self, rid: u64) -> Option<MonEntry> {
        let pos = self.out_position(rid)?;
        let entry = self.entries.swap_remove(pos);
        if let Some(index) = &mut self.out_index {
            index.remove(&rid);
            if let Some(moved) = self.entries.get(pos).and_then(MonEntry::out_ref) {
                index.insert(moved, pos as u32);
            }
            if self.entries.len() < Self::INDEX_FROM / 2 {
                self.out_index = None;
            }
        }
        Some(entry)
    }

    /// Keeps the entries `keep` accepts.
    pub fn retain(&mut self, keep: impl FnMut(&MonEntry) -> bool) {
        self.entries.retain(keep);
        self.out_index = None;
    }
}

impl<'a> IntoIterator for &'a MonitorList {
    type Item = &'a MonEntry;
    type IntoIter = core::slice::Iter<'a, MonEntry>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter()
    }
}

impl<'a> IntoIterator for &'a mut MonitorList {
    type Item = &'a mut MonEntry;
    type IntoIter = core::slice::IterMut<'a, MonEntry>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter_mut()
    }
}

impl core::ops::Deref for MonitorList {
    type Target = [MonEntry];
    fn deref(&self) -> &[MonEntry] {
        &self.entries
    }
}

impl core::ops::DerefMut for MonitorList {
    /// Entries may be updated in place (GC moves their terms) but not added,
    /// removed or reordered here, which keeps the index valid.
    fn deref_mut(&mut self) -> &mut [MonEntry] {
        &mut self.entries
    }
}

/// When the alias of a `monitor/3` monitor (`{alias, Mode}`) is deactivated besides an
/// explicit `unalias/1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasMode {
    /// `explicit_unalias`: only by `unalias/1`.
    ExplicitUnalias,
    /// `demonitor`: also when the monitor is removed (`demonitor/1,2`).
    Demonitor,
    /// `reply_demonitor`: also when the first message arrives through the alias (which
    /// also removes the monitor).
    ReplyDemonitor,
    /// `alias([reply])`, an alias without a monitor: also when the first message arrives
    /// through it.
    Reply,
}

/// Saved trap state of a preemptible long-running BIF.
pub struct Trap {
    pub bif: usize,
    pub state: Box<dyn std::any::Any + Send>,
}

impl Trap {
    pub(crate) fn saved<T: 'static>(&self) -> Option<&T> {
        self.state.downcast_ref()
    }
}

impl Process {
    /// Saves the continuation of a BIF that traps. At most one BIF continuation is in flight
    /// per process: a pending one here is a runtime defect and stops the instance. Neither
    /// this nor [`Process::take_trap_state`] ever drops a continuation: only process exit and
    /// hibernation discard one (`scheduler.rs`), so no BIF runs another BIF state's destructor.
    /// The exception are the continuations of a scope that is ending ([`Process::drop_trap`]).
    pub(crate) fn put_trap(&mut self, trap: Trap) {
        if self.trap.is_some() {
            assert!(crate::scope::current().is_ending(), "a BIF continuation is already pending");
            self.drop_trap();
        }
        // The slot is empty: forgetting the `None` it held drops nothing.
        core::mem::forget(self.trap.replace(trap));
    }

    /// In a scope that is ending a BIF gives up wherever it is (`scope::meter`), also before it has
    /// taken its continuation. What runs until the scope is stopped resumes none.
    #[cold]
    #[inline(never)]
    fn drop_trap(&mut self) {
        self.trap = None;
    }

    /// The continuation of BIF `id` of type `T`, if this call resumes one. A continuation of
    /// another BIF is left in place. A continuation of `id` with another type is a runtime
    /// defect and stops the instance without dropping it.
    #[inline]
    pub(crate) fn take_trap_state<T: 'static>(&mut self, id: usize) -> Option<Box<T>> {
        self.trap.as_ref()?;
        self.resume_trap(id)
    }

    fn resume_trap<T: 'static>(&mut self, id: usize) -> Option<Box<T>> {
        if crate::scope::current().is_ending() {
            self.drop_trap();
        }
        let trap = self.trap.take()?;
        if trap.bif != id {
            // The slot is empty after `take`: forgetting the `None` it held drops nothing.
            core::mem::forget(self.trap.replace(trap));
            return None;
        }
        if trap.saved::<T>().is_none() {
            core::mem::forget(trap);
            panic!("BIF continuation {id:#x} has another state type");
        }
        // SAFETY: the box holds a `T` (checked just above), as in `Box::<dyn Any>::downcast`,
        // whose mismatch branch this avoids: it would hand the box back to be dropped.
        Some(unsafe { Box::from_raw(Box::into_raw(trap.state).cast::<T>()) })
    }
}

type DirtyWork = Box<dyn FnOnce(&mut Process) -> Result<u64, crate::bif::Exc> + Send>;

/// A pending dirty-scheduler call.
pub enum DirtyCall {
    // The compiled NIF continuation resumes on the dirty thread.
    Nif { io: bool },
    // A Rust step returns before its job runs on the dirty thread's OS stack.
    Job { io: bool, work: DirtyWork },
    // Protect the result against GC until the next normal step takes it.
    Done(Result<u64, crate::bif::Exc>),
}

pub(crate) struct CallHistory {
    pub size: usize,
    pub calls: std::collections::VecDeque<(&'static str, &'static str, u8)>,
}

pub(crate) struct Link {
    pub peer: Eterm,
    pub priority: bool,
}

#[repr(C)]
pub struct Process {
    pub ctx: ProcessCtx,
    // ---- asm-visible extension ----
    pub switch_sp: AbiUsize,
    pub yield_reason: u64,
    pub ret_val: u64,
    pub stack_lo: AbiUsize,
    pub stack_hi: AbiUsize,
    /// Read by compiled code before inlining a potentially overridden BIF.
    /// This pointer also keeps `cs_regs` 16-byte aligned.
    pub(crate) nif_modules: AbiSlot<&'static crate::nif::NifModules>,
    pub cs_regs: [u64; 8],
    /// beamc (OS-stack) calling convention: helper to re-invoke when a suspended process is
    /// resumed, and its saved arguments 1..=3 (argument 0 is always `ctx`).
    pub resume_fn: AbiUsize,
    pub resume_args: [u64; 3],
    /// Set by the owning normal scheduler for the duration of a run slice.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fast_mfa_cache: AbiPtr<crate::exports::fast_mfa::Cache>,
    // ---- Rust-only state ----
    /// Resolved `(module, function, arity)` saved when `resolve_call` unwraps `erlang:apply/2,3`
    /// into a trapping/blocking BIF, so resume does not re-parse mutated `x_regs` as `apply`.
    /// Any yield that rewrites `entry` (such as `Y_HIBERNATE`) must leave this `None`.
    pub(crate) apply_resume: Option<(Eterm, Eterm, u64)>,
    pub id: u64,
    /// Where the process runs: all it can name is looked up from here.
    pub(crate) scope: crate::scope::ScopeRef,
    pub heap: ProcHeap,
    pub(crate) max_heap: crate::max_heap::MaxHeap,
    pub mbox: MsgQueue,
    pub stack: Option<Stack>,
    #[cfg(target_arch = "wasm32")]
    pub(crate) wasm: crate::wasm::Execution,
    #[cfg(target_arch = "wasm32")]
    wasm_x_extra: Option<Box<[u64; abi::CTX_X_EXTRA_COUNT]>>,
    pub entry: Entry,
    pub started: bool,
    pub hibernating: bool,
    pub(crate) links: Vec<Link>,
    pub(crate) suspensions: Vec<(Eterm, u32)>,
    pub(crate) suspended_by: Vec<Eterm>,
    /// An op this process waits on in a busy reactor host port's queue: the scheduler keeps
    /// the process suspended until the op is done (`port.rs` `HostQueue`).
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    pub(crate) host_port_wait: Option<crate::port::HostSlot>,
    pub(crate) system_tasks: Vec<crate::process_request::Request>,
    pub monitors: MonitorList,
    pub trap_exit: bool,
    pub(crate) async_dist: bool,
    /// `process_flag(sensitive, true)`: `process_info` hides what the process holds.
    pub(crate) sensitive: bool,
    // Pack flags together so the mark pointer fits before the next
    // cache line. Shared follows Process at a 64-byte boundary.
    pub(crate) literal_borrower: bool,
    #[cfg(test)]
    pub(crate) in_bif: bool,
    pub(crate) literal_sweep_requested: bool,
    /// The monitors this process set on pids already gone: their `'DOWN'` signals reach it once
    /// it is scheduled out, yields or monitors another local process (`scheduler::send_late_downs`).
    pub(crate) late_downs: Vec<(u64, bool)>,
    /// `process_flag(error_handler, Module)`: the module undefined calls go to.
    pub(crate) error_handler: Eterm,
    /// Final exit reason (owned off-heap so it survives heap release).
    pub exit_reason: Option<OwnedTerm>,
    /// Set when an exit signal killed the process; acted upon at the next safe point.
    pub pending_exit: PendingExit,
    pub name: Option<Eterm>,
    /// Process-private dictionary whose keys and values are GC roots.
    pub dict: ProcDict,
    /// Explicit root stack for Rust-native code.
    pub roots: Vec<Eterm>,
    /// Number of live x registers at the current GC point.
    pub live_x: usize,
    /// Active aliases: `(ref id, priority)`.
    pub aliases: Vec<(u64, bool)>,
    /// Aliases that are also monitor references (`monitor/3` `{alias, Mode}`).
    pub monitor_aliases: Vec<(u64, AliasMode)>,
    /// Generation of the armed `receive ... after` timer.
    pub recv_timer: Option<u64>,
    /// Where that timer sits: its scheduler and wheel node, to remove it when the wait ends.
    pub(crate) recv_timer_at: (usize, usize),
    pub(crate) recv_timer_deadline: u64,
    pub(crate) paused_recv_ms: Option<u64>,
    pub trap: Option<Trap>,
    pub(crate) exit_state: Option<Box<crate::scheduler::ExitState>>,
    /// Raw return addresses captured at the last exception (lazy stacktrace).
    pub raw_trace: Vec<usize>,
    pub reductions: u64,
    pub(crate) call_history: Option<Box<CallHistory>>,
    pub dirty: Option<DirtyCall>,
    pub ports: Vec<u64>,
    pub spawned_by: Eterm,
    pub initial_call: (Eterm, Eterm, u32),
    pub context_switches: u64,
    /// BIF selected by `beamrt_apply_mfa` for the x-register BIF trampoline: `(index, arity)`.
    pub pending_bif: (usize, usize),
    /// NIF call in flight across a dirty-scheduler migration (`nif_bridge::call_nif_xregs`).
    pub nif_call: Option<Box<crate::nif::NifCall>>,
    pub(crate) seq_trace: Option<Box<crate::trace::SeqTrace>>,
    pub(crate) long_message_queue: Option<u64>,
    // Only processes reaching a deep stack allocate a return register save area.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) return_marks: Option<Box<crate::gc::marks::Marks>>,
    /// Two-slot MRU cache of `(port_id, Arc<Driver>)` for steady-state socket I/O,
    /// invalidated lock-free via `Driver::is_port_removed()` when a port leaves `PortTable`.
    #[cfg(not(target_os = "wasi"))]
    pub(crate) inet_cache: [(u64, Option<Arc<crate::net::prim_inet::Driver>>); 2],
}

// tools/machev-probe/layout.py reads these fields from a second image.
// Keep the two Linux x86-64 builds (with and without test-process) in sync.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const _: () = {
    assert!(core::mem::size_of::<Entry>() == 16);
    assert!(core::mem::size_of::<Process>() == 1656);
    assert!(offset_of!(Process, ctx) == 0);
    assert!(offset_of!(Process, yield_reason) == 248);
    assert!(offset_of!(Process, stack_lo) == 264);
    assert!(offset_of!(Process, stack_hi) == 272);
    assert!(offset_of!(Process, id) == 424);
    assert!(offset_of!(Process, scope) == 432);
    assert!(offset_of!(Process, heap) == 440);
    assert!(offset_of!(Process, mbox) == 760);
    assert!(offset_of!(Process, links) == 1008);
    assert!(offset_of!(Process, monitors) == 1104);
    assert!(offset_of!(Process, trap_exit) == 1136);
    assert!(offset_of!(Process, pending_exit) == 1200);
    assert!(offset_of!(Process, name) == 1224);
    assert!(offset_of!(Process, dict) == 1240);
    assert!(offset_of!(Process, roots) == 1264);
    assert!(offset_of!(Process, reductions) == 1456);
    assert!(offset_of!(Process, context_switches) == 1560);
    assert!(offset_of!(Process, literal_borrower) == 1139);
    assert!(offset_of!(Process, return_marks) == 1616);
};

unsafe impl Send for Process {}

/// Cross-thread visible part of a process.
///
/// 64-byte aligned so sender-hot fields (`inbound`, `state`, `home` in line 0) never
/// false-share a cache line with the receiver-hot, almost-always-zero `prio_hint`
/// (line 1, read on every `beamrt_recv_peek_thunk`), while keeping `size_of::<Shared>()`
/// compact for 100k-process workloads.
#[repr(C, align(64))]
pub struct Shared {
    // ---- Cache line 0: sender / scheduler write-hot fields (64 bytes) ----
    pub inbound: SignalQueue,
    pub state: AtomicU32,
    pub priority: AtomicU8,
    pub alive: AtomicBool,
    /// Runtime-internal service process (the `user` I/O server, ...): does not keep a
    /// standalone executable alive once every other process is done.
    pub system: AtomicBool,
    /// Set (under the name lock) before `register_name` gives this process a name, never cleared.
    /// `finalize` reads it after clearing `alive`: both are SeqCst, so a registration that saw the
    /// process alive is seen here, and only then does the exit take the name lock.
    pub named: AtomicBool,
    pub id: u64,
    /// Generation of the receive timer that fired (0 = none).
    pub timed_out: AtomicU64,
    pub wait_gen: AtomicU64,
    /// Time at which an armed idle-heap timer may collect this process. Zero if unarmed.
    pub(crate) idle_heap_deadline: AtomicU64,
    /// Scheduler that last ran the process.
    pub home: AtomicUsize,
    // ---- Cache line 1: receiver-hot read-mostly + cold fields ----
    /// Number of EEP-76 priority messages pushed to `inbound` but not yet fetched: lets
    /// `recv_peek` pull them in immediately (signal order is still `inbound` order).
    pub prio_hint: AtomicUsize,
    /// Latest swept persistent-term generation, or NO_BORROW before the first shared read.
    pub(crate) literal_generation: AtomicU64,
    /// Owned group leader pid, including boxed external pids. Unset means `user`.
    pub group_leader: Mutex<Option<OwnedTerm>>,
    /// `erlang:trace/3` flags and tracer.
    pub(crate) trace: crate::trace::procs::TraceState,
}

/// Heap-allocated process: `Process` at offset 0, shared state after it.
#[repr(C)]
pub struct ProcCell {
    pub p: UnsafeCell<Process>,
    pub sh: Shared,
}

unsafe impl Sync for ProcCell {}
unsafe impl Send for ProcCell {}

pub type ProcRef = Arc<ProcCell>;

impl ProcCell {
    #[inline]
    pub fn ctx(&self) -> *mut ProcessCtx {
        self.p.get() as *mut ProcessCtx
    }
    /// # Safety
    /// Caller must be the thread currently owning the process (running it or creating it).
    #[allow(clippy::mut_from_ref)]
    #[inline]
    pub unsafe fn proc_mut(&self) -> &mut Process {
        &mut *self.p.get()
    }
    pub fn pid(&self) -> Eterm {
        Eterm::from_pid(self.sh.id)
    }
    /// The scope the process runs in: set when it is made, never changed.
    #[inline]
    pub(crate) fn scope(&self) -> crate::scope::ScopeRef {
        // SAFETY: written before the cell is shared, only read since.
        unsafe { (*self.p.get()).scope }
    }
}

impl Drop for ProcCell {
    fn drop(&mut self) {
        // Signals that raced with the exit (link/monitor requests) get `noproc` answers.
        let sigs = self.sh.inbound.take_all();
        if !sigs.is_empty() {
            crate::scheduler::answer_dead_signals(self.sh.id, sigs);
        }
    }
}

/// Recovers the process from a context pointer.
///
/// # Safety
/// `ctx` must come from a live process owned by the calling thread.
#[inline]
pub unsafe fn from_ctx<'a>(ctx: *mut ProcessCtx) -> &'a mut Process {
    &mut *(ctx as *mut Process)
}

/// # Safety
/// `ctx` must come from a live process.
#[inline]
pub unsafe fn cell_from_ctx<'a>(ctx: *mut ProcessCtx) -> &'a ProcCell {
    &*(ctx as *const ProcCell)
}

impl Process {
    abi_slot::accessors! {
        #[cfg(not(target_arch = "wasm32"))]
        switch_sp, set_switch_sp: usize;
        stack_lo, set_stack_lo: usize;
        stack_hi, set_stack_hi: usize;
        resume_fn, set_resume_fn: usize;
        #[cfg(not(target_arch = "wasm32"))]
        fast_mfa_cache, set_fast_mfa_cache: *mut crate::exports::fast_mfa::Cache;
    }

    /// The modules whose NIFs the process calls.
    #[inline(always)]
    pub(crate) fn nif_modules(&self) -> &'static crate::nif::NifModules {
        abi_slot::unpack(&self.nif_modules)
    }

    pub fn new(id: u64, entry: Entry, min_heap: usize, stack: Stack) -> Self {
        Self::in_scope(id, crate::scope::current(), entry, min_heap, stack)
    }

    /// A process that is to run in `scope`.
    #[inline(always)]
    pub(crate) fn in_scope(id: u64, scope: crate::scope::ScopeRef, entry: Entry, min_heap: usize, stack: Stack) -> Self {
        let heap = ProcHeap::new(min_heap.max(MIN_HEAP_SIZE));
        let (top, lim) = (heap.young.start(), heap.young.end());
        let lo = stack.lo;
        let hi = stack.hi;
        Process {
            ctx: ProcessCtx {
                heap_top: abi_slot::pack(top),
                heap_limit: abi_slot::pack(lim),
                #[cfg(not(target_arch = "wasm32"))]
                stack_limit: abi_slot::pack(((hi & !15) - crate::asm_ctx::STACK_INITIAL) as *mut u64),
                #[cfg(target_arch = "wasm32")]
                stack_limit: abi_slot::pack(lo as *mut u64),
                sched_os_sp: abi_slot::pack(core::ptr::null_mut()),
                reds_left: abi::CONTEXT_REDS,
                pid: Eterm::from_pid(id).0,
                exc_class: abi::EXC_NONE,
                exc_reason: Eterm::NIL.0,
                exc_trace: Eterm::NIL.0,
                catch_sp: abi_slot::pack(core::ptr::null_mut()),
                saved_pc: abi_slot::pack(0),
                saved_sp: abi_slot::pack(0),
                scheduler_ptr: abi_slot::pack(core::ptr::null_mut()),
                x_regs: [Eterm::NIL.0; abi::CTX_X_REG_COUNT],
                #[cfg(not(target_arch = "wasm32"))]
                x_extra: abi_slot::pack(lo as *mut u64),
                #[cfg(target_arch = "wasm32")]
                x_extra: abi_slot::pack(core::ptr::null_mut()),
            },
            switch_sp: abi_slot::pack(0),
            yield_reason: Y_NONE,
            ret_val: 0,
            stack_lo: abi_slot::pack(lo),
            stack_hi: abi_slot::pack(hi),
            nif_modules: abi_slot::pack(scope.nif_modules),
            cs_regs: [0; 8],
            resume_fn: abi_slot::pack(0),
            resume_args: [0; 3],
            #[cfg(not(target_arch = "wasm32"))]
            fast_mfa_cache: abi_slot::pack(core::ptr::null_mut()),
            #[cfg(not(target_arch = "wasm32"))]
            return_marks: None,
            apply_resume: None,
            id,
            scope,
            heap,
            max_heap: crate::max_heap::MaxHeap::current_default(),
            mbox: MsgQueue::new(),
            stack: Some(stack),
            #[cfg(target_arch = "wasm32")]
            wasm: Default::default(),
            #[cfg(target_arch = "wasm32")]
            wasm_x_extra: None,
            entry,
            started: false,
            hibernating: false,
            links: Vec::new(),
            suspensions: Vec::new(),
            suspended_by: Vec::new(),
            #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
            host_port_wait: None,
            system_tasks: Vec::new(),
            monitors: MonitorList::default(),
            trap_exit: false,
            async_dist: false,
            sensitive: false,
            late_downs: Vec::new(),
            error_handler: crate::atom!("error_handler"),
            exit_reason: None,
            pending_exit: PendingExit::None,
            name: None,
            dict: ProcDict::default(),
            roots: Vec::new(),
            live_x: abi::CTX_X_REG_COUNT,
            aliases: Vec::new(),
            monitor_aliases: Vec::new(),
            recv_timer: None,
            recv_timer_at: (0, usize::MAX),
            recv_timer_deadline: 0,
            paused_recv_ms: None,
            trap: None,
            exit_state: None,
            raw_trace: Vec::new(),
            reductions: 0,
            call_history: None,
            dirty: None,
            #[cfg(test)]
            in_bif: false,
            ports: Vec::new(),
            spawned_by: Eterm::NIL,
            initial_call: (Eterm::UNDEFINED, Eterm::UNDEFINED, 0),
            context_switches: 0,
            pending_bif: (0, 0),
            nif_call: None,
            seq_trace: None,
            long_message_queue: None,
            literal_borrower: false,
            literal_sweep_requested: false,
            #[cfg(not(target_os = "wasi"))]
            inet_cache: [(0, None), (0, None)],
        }
    }

    #[cfg(not(target_os = "wasi"))]
    #[inline]
    pub(crate) fn clear_inet_cache(&mut self) {
        self.inet_cache[0] = (0, None);
        self.inet_cache[1] = (0, None);
    }

    #[cfg(not(target_os = "wasi"))]
    #[inline]
    pub(crate) fn clear_removed_inet_cache(&mut self) {
        for slot in &mut self.inet_cache {
            if slot.1.as_ref().is_some_and(|d| d.is_port_removed()) {
                *slot = (0, None);
            }
        }
    }

    /// Adds a peer, returning whether a link signal still needs to be sent.
    /// A remote link signal leaves an existing local priority option alone.
    pub(crate) fn add_link(&mut self, peer: Eterm, priority: Option<bool>) -> bool {
        if let Some(link) = self.links.iter_mut().find(|link| same_peer(link.peer, peer)) {
            if let Some(priority) = priority {
                link.priority = priority;
            }
            return false;
        }
        self.links.push(Link {
            peer,
            priority: priority.unwrap_or(false),
        });
        true
    }

    pub(crate) fn remove_link(&mut self, peer: Eterm) -> Option<Link> {
        let index = self.links.iter().position(|link| same_peer(link.peer, peer))?;
        Some(self.links.swap_remove(index))
    }

    /// Sets the priority; the one before.
    pub(crate) fn set_priority(&mut self, prio: Priority) -> Priority {
        let queued_by = self.scope.priority_base + prio as u8;
        Priority::from_u8(self.shared().priority.swap(queued_by, Ordering::Relaxed))
    }

    #[inline]
    pub fn pid(&self) -> Eterm {
        Eterm::from_pid(self.id)
    }
    #[inline]
    pub fn ctx_ptr(&mut self) -> *mut ProcessCtx {
        &mut self.ctx as *mut ProcessCtx
    }
    /// Places `msg` in the message queue (`'receive'` trace event included).
    #[inline]
    pub(crate) fn enqueue_msg(&mut self, msg: OwnedTerm, priority: bool) {
        let term = msg.term;
        self.mbox.push(msg, priority);
        crate::trace::procs::received(self, term);
    }

    /// [`Self::enqueue_msg`] for a message from another scope.
    pub(crate) fn enqueue_foreign(&mut self, msg: OwnedTerm, priority: bool) {
        let term = msg.term;
        self.mbox.push_foreign(msg, priority);
        crate::trace::procs::received(self, term);
    }

    /// The shared half of this process. It lives outside the `UnsafeCell<Process>`, so the
    /// reference does not alias `&mut Process` and stays valid while the process exists.
    #[inline]
    pub fn shared<'a>(&self) -> &'a Shared {
        unsafe { &(*(self as *const Process as *const ProcCell)).sh }
    }
    pub fn is_rust_native(&self) -> bool {
        match self.entry {
            #[cfg(any(test, feature = "test-process"))]
            Entry::Rust(_) => true,
            #[cfg(not(target_arch = "wasm32"))]
            Entry::Port(_) => true,
            _ => matches!(self.entry, Entry::UserIo(_) | Entry::Scope(_)),
        }
    }
    /// Whether an exit signal is left to the process's own code to act on: that of a native
    /// Rust body, whose frames are to be left first, and that of a scope's runner, which ends the
    /// scope first.
    pub(crate) fn ends_by_itself(&self) -> bool {
        matches!(self.entry, Entry::Scope(_))
            || cfg!(not(target_arch = "wasm32")) && self.is_rust_native() && self.started
    }
    /// Minimum fragment + overflow backlog (in words) before fragment pressure alone triggers GC.
    /// Small message-passing actors (e.g. default 233-word young heap) otherwise collect every
    /// few medium messages and repeatedly re-evacuate their live state. Disabled when
    /// `max_heap_size` is configured so tight-limit processes preserve exact base GC thresholds,
    /// and paired with [`Self::FRAG_GC_MAX_CHUNKS`] (only once backlog exceeds `young.words()`)
    /// so bursts of tiny fragments never drain the TLS block pool or trigger earlier than base
    /// on large-heap actors.
    pub(crate) const FRAG_GC_MIN_WORDS: usize = 2048;
    /// Cap attached MBUF chunks per actor before triggering minor GC (once `backlog > young.words()`).
    /// Matches `SMALL_CLASS_LOCAL_MAX` (64) now that `HeapFrag` is an O(1) intrusive MBUF list,
    /// amortizing minor GC on small-message actors ~4x while `FRAG_GC_MIN_WORDS` and `max_heap_size`
    /// still bound per-process memory.
    pub(crate) const FRAG_GC_MAX_CHUNKS: usize = 64;

    #[inline]
    pub(crate) fn frag_gc_limit(&self) -> usize {
        if self.max_heap.size() != 0 {
            return self.heap.young.words();
        }
        self.heap.young.words().max(Self::FRAG_GC_MIN_WORDS)
    }

    #[inline]
    pub(crate) fn frag_gc_due(&self) -> bool {
        let backlog = self.heap.frag_words + self.heap.overflow.used_words();
        backlog > self.frag_gc_limit()
            || (self.heap.frag_chunks >= Self::FRAG_GC_MAX_CHUNKS
                && backlog > self.heap.young.words())
    }

    /// True when the young heap was exhausted or fragments grew large: GC at the next safe point.
    pub fn gc_wanted(&self) -> bool {
        std::ptr::eq(self.ctx.heap_limit(), self.ctx.heap_top())
            && self.ctx.heap_limit() != self.heap.young.end()
            || self.frag_gc_due()
            || self.heap.binary_gc_due()
    }
    /// Words still free in the young heap.
    pub fn heap_free(&self) -> usize {
        (self.ctx.heap_limit() as usize - self.ctx.heap_top() as usize) / 8
    }
    /// Total words owned by the heap (young capacity + old + fragments).
    pub fn heap_words(&self) -> usize {
        self.heap.young.words()
            + self.heap.old.as_ref().map(|b| b.words()).unwrap_or(0)
            + self.heap.frag_words
            + self.heap.overflow.used_words()
    }
    /// Native stacks are slices of shared mappings. Charge the logical window
    /// actually granted by the stack allocator, including growth and hibernation.
    /// Wasm chunks and the process record go through FailStop.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn stack_window(&self) -> usize {
        self.stack.as_ref().map_or(0, |stack| stack.hi.saturating_sub(self.ctx.stack_limit() as usize))
    }

    #[cfg(target_arch = "wasm32")]
    pub(crate) fn stack_window(&self) -> usize {
        0
    }

    /// (The least that a system of that kind has.)
    pub(crate) const STACK_PAGE: usize = if cfg!(target_os = "macos") { 16 << 10 } else { 4 << 10 };

    /// What an account is charged for the stack: the window, in whole pages.
    pub(crate) fn stack_pages(&self) -> usize {
        self.stack_window().next_multiple_of(Self::STACK_PAGE)
    }

    /// Gives the pages of a stack that grew back to the system, if its scope has a limit: it pays for them
    /// no longer. A stack of one page keeps it, as the program's own keep all of theirs: it is for the next
    /// process, and there are never more of them than a scope had paid for at once.
    ///
    /// # Safety
    /// Nothing on the stack is used any more.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) unsafe fn release_deep_stack(&self) {
        if let Some(stack) = self.stack.as_ref().filter(|_| self.stack_pages() > Self::STACK_PAGE && crate::account::is_limited()) {
            // SAFETY: the caller's contract; the stack lies in a mapped slab, from page to page.
            unsafe { crate::sys::memory::release_stack_pages(stack.lo, stack.hi - stack.lo) };
        }
    }

    /// Storage owned by this process. Shared off-heap payloads are accounted separately.
    pub(crate) fn memory_bytes(&self) -> usize {
        let heap = &self.heap;
        let block_bytes = (heap.young.words() + heap.old.as_ref().map_or(0, Block::words)) * 8;
        let fragment_bytes = heap.frags.allocated_bytes()
            + heap.overflow.allocated_bytes()
            + heap.survivors.iter().map(HeapFrag::allocated_bytes).sum::<usize>();
        #[cfg(not(target_arch = "wasm32"))]
        let stack_bytes = self.stack_window()
            + self.return_marks.as_ref().map_or(0, |marks| marks.allocated_bytes());
        #[cfg(target_arch = "wasm32")]
        let stack_bytes = self.stack.as_ref().map_or(0, Stack::allocated_bytes)
            + self.wasm_x_extra.as_ref().map_or(0, |regs| size_of_val(regs.as_ref()));
        core::mem::size_of::<ProcCell>() + block_bytes + fragment_bytes + stack_bytes
            + self.mbox.allocated_bytes()
            + self.dict.allocated_bytes()
    }

    /// Attaches a received message fragment to the heap.
    pub fn attach_frag(&mut self, frag: HeapFrag) {
        self.heap.attach_frag(frag);
        if self.frag_gc_due() || self.heap.binary_gc_due() {
            // Force compiled code into `beamrt_gc_alloc` at its next allocation.
            self.ctx.set_heap_limit(self.ctx.heap_top());
        }
    }
    /// x register `i` (`0..CTX_X_MAX_ARGS`); registers `>= 16` live in `ctx.x_extra`.
    #[inline]
    pub fn x(&self, i: usize) -> Eterm {
        if i < abi::CTX_X_REG_COUNT {
            Eterm(self.ctx.x_regs[i])
        } else {
            self.x_at(i)
        }
    }
    /// Sets x register `i` (`0..CTX_X_MAX_ARGS`).
    #[inline]
    pub fn set_x(&mut self, i: usize, t: Eterm) {
        if i < abi::CTX_X_REG_COUNT {
            self.ctx.x_regs[i] = t.0;
        } else {
            self.set_x_at(i, t);
        }
    }
    /// Slow path of [`Process::x`] for overflow registers.
    pub fn x_at(&self, i: usize) -> Eterm {
        if i < abi::CTX_X_REG_COUNT {
            return Eterm(self.ctx.x_regs[i]);
        }
        assert!(i < abi::CTX_X_MAX_ARGS, "x register {i} out of range");
        #[cfg(target_arch = "wasm32")]
        if self.ctx.x_extra().is_null() {
            return Eterm::NIL;
        }
        unsafe { Eterm(*self.ctx.x_extra().add(i - abi::CTX_X_REG_COUNT)) }
    }
    /// Slow path of [`Process::set_x`] for overflow registers.
    pub fn set_x_at(&mut self, i: usize, t: Eterm) {
        if i < abi::CTX_X_REG_COUNT {
            self.ctx.x_regs[i] = t.0;
            return;
        }
        self.x_extra()[i - abi::CTX_X_REG_COUNT] = t.0;
    }
    #[cfg(target_arch = "wasm32")]
    pub(crate) fn release_wasm_x_extra(&mut self) {
        self.ctx.x_extra = abi_slot::pack(core::ptr::null_mut());
        drop(self.wasm_x_extra.take());
    }

    /// The `x[16..256]` overflow registers (`ctx.x_extra`, see [`ProcessCtx::x_extra`]).
    pub fn x_extra(&mut self) -> &mut [u64; abi::CTX_X_EXTRA_COUNT] {
        #[cfg(target_arch = "wasm32")]
        if self.ctx.x_extra().is_null() {
            let regs = self.wasm_x_extra.get_or_insert_with(|| Box::new([Eterm::NIL.0; abi::CTX_X_EXTRA_COUNT]));
            self.ctx.x_extra = abi_slot::pack(regs.as_mut_ptr());
        }
        assert!(!self.ctx.x_extra().is_null(), "process without x_extra");
        unsafe { &mut *(self.ctx.x_extra() as *mut [u64; abi::CTX_X_EXTRA_COUNT]) }
    }
}

impl TermAlloc for Process {
    #[inline]
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        let top = self.ctx.heap_top();
        let avail = (self.ctx.heap_limit() as usize - top as usize) / 8;
        if words <= avail {
            self.ctx.set_heap_top(unsafe { top.add(words) });
            return top;
        }
        // Young heap full: allocate in an overflow fragment (never GC inside Rust code);
        // pull the limit down so compiled code enters `beamrt_gc_alloc` next time.
        self.ctx.set_heap_limit(self.ctx.heap_top());
        self.heap.overflow.alloc_words(words)
    }
    fn free_words(&self) -> usize {
        self.heap_free().max(self.heap.overflow.free_words())
    }
    #[cfg(any(target_arch = "wasm32", test))]
    #[inline]
    fn reserve_bignum(&mut self, max_limbs: usize) -> Option<crate::heap::BignumSlot<'_>> {
        // SAFETY: the visible allocation range lies inside the young heap,
        // and borrowing ctx prevents further allocation until the slot closes.
        unsafe { crate::heap::BignumSlot::reserve(&mut self.ctx, max_limbs) }
    }

    fn track_offheap(&mut self, obj: *mut u64) {
        crate::scope::keep(&mut self.heap.mso, obj);
        self.heap.charge_binary(obj);
        if self.heap.binary_gc_due() {
            self.ctx.set_heap_limit(self.ctx.heap_top());
        }
    }
}

// ------------------------------------------------------------------------------------------
// Rust-native process API
// ------------------------------------------------------------------------------------------

/// Handle given to Rust-native process bodies. Terms obtained from it live on the process
/// heap/fragments and stay valid until the next GC point (`gc`, `gc_if_needed`); keep terms
/// that must survive a GC in `x` registers or [`Proc::push_root`].
///
/// A test body can resume on another OS thread. Do not access thread locals
/// in a suspending frame, or carry thread-bound guards across Proc calls.
/// Put such work in a separate step, as the runtime adapters do.
#[cfg(any(test, feature = "test-process"))]
pub struct Proc {
    p: *mut Process,
}

/// Panic payload used to unwind a Rust-native process that was killed.
#[cfg(any(test, feature = "test-process"))]
pub struct KillToken;

#[cfg(any(test, feature = "test-process"))]
impl Proc {
    /// # Safety
    /// `p` must be the currently running process.
    #[inline(never)]
    pub unsafe fn from_raw(p: *mut Process) -> Proc {
        Proc { p }
    }
    #[allow(clippy::mut_from_ref)]
    #[inline(never)]
    pub fn process(&self) -> &mut Process {
        unsafe { &mut *self.p }
    }
    #[inline(never)]
    pub fn pid(&self) -> Eterm {
        self.process().pid()
    }
    #[inline(never)]
    pub fn id(&self) -> u64 {
        self.process().id
    }

    // ---- term building ----
    #[inline(never)]
    pub fn tuple(&mut self, elems: &[Eterm]) -> Eterm {
        crate::heap::make_tuple(self.process(), elems)
    }
    #[inline(never)]
    pub fn list(&mut self, elems: &[Eterm]) -> Eterm {
        crate::heap::make_list(self.process(), elems)
    }
    #[inline(never)]
    pub fn cons(&mut self, h: Eterm, t: Eterm) -> Eterm {
        crate::heap::make_cons(self.process(), h, t)
    }
    #[inline(never)]
    pub fn binary(&mut self, b: &[u8]) -> Eterm {
        crate::heap::make_binary(self.process(), b)
    }
    #[inline(never)]
    pub fn int(&mut self, v: i64) -> Eterm {
        crate::heap::make_int(self.process(), v)
    }
    #[inline(never)]
    pub fn float(&mut self, f: f64) -> Eterm {
        crate::heap::make_float(self.process(), f)
    }
    #[inline(never)]
    pub fn atom(&self, name: &str) -> Eterm {
        crate::atom::atom(name)
    }
    #[inline(never)]
    pub fn make_ref(&mut self) -> Eterm {
        let id = crate::scheduler::new_ref_id();
        crate::heap::make_ref(self.process(), id, 0)
    }

    // ---- roots & GC ----
    #[inline(never)]
    pub fn x(&self, i: usize) -> Eterm {
        self.process().x(i)
    }
    #[inline(never)]
    pub fn set_x(&mut self, i: usize, t: Eterm) {
        self.process().set_x(i, t)
    }
    #[inline(never)]
    pub fn push_root(&mut self, t: Eterm) -> usize {
        self.process().roots.push(t);
        self.process().roots.len() - 1
    }
    #[inline(never)]
    pub fn root(&self, i: usize) -> Eterm {
        self.process().roots[i]
    }
    #[inline(never)]
    pub fn pop_root(&mut self) -> Option<Eterm> {
        self.process().roots.pop()
    }
    /// Full-precision GC (roots: x registers, root stack, dictionary).
    #[inline(never)]
    pub fn gc(&mut self, major: bool) {
        let p = self.process();
        p.ctx.set_saved_pc(0);
        crate::gc::collect(p, 0, major);
        #[cfg(not(target_arch = "wasm32"))]
        self.check_kill();
    }
    /// GC only when the heap asked for one.
    #[inline(never)]
    pub fn gc_if_needed(&mut self) {
        if self.process().gc_wanted() {
            self.gc(false);
        }
    }

    // ---- scheduling ----
    /// Voluntarily ends the time slice.
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn yield_now(&mut self) {
        let p = self.process();
        p.yield_reason = Y_YIELD;
        unsafe { crate::asm_ctx::suspend(p.ctx_ptr()) };
        self.check_kill();
    }
    #[cfg(all(test, not(target_arch = "wasm32")))]
    #[inline(never)]
    pub(crate) fn wait_bif(&mut self) {
        let process = self.process();
        process.yield_reason = Y_WAIT;
        unsafe { crate::asm_ctx::suspend(process.ctx_ptr()) };
        self.check_kill();
    }

    /// Consumes reductions like compiled code does at every call/loop edge.
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn bump_reds(&mut self, n: i64) {
        let p = self.process();
        p.ctx.reds_left -= n;
        if p.ctx.reds_left <= 0 {
            self.yield_now();
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub(crate) fn check_kill(&mut self) {
        let p = self.process();
        if p.pending_exit.is_some() {
            crate::scheduler::die_now(p);
        }
    }

    // ---- messaging ----
    #[inline(never)]
    pub fn send(&mut self, dest: Eterm, msg: Eterm) {
        let _ = crate::scheduler::send(Some(self.process()), dest, msg, false);
    }
    /// `erlang:send(Alias, Msg, [priority])`.
    #[inline(never)]
    pub fn send_priority(&mut self, alias: Eterm, msg: Eterm) {
        let _ = crate::scheduler::send(Some(self.process()), alias, msg, true);
    }
    /// Selective receive: returns the first message for which `matches` is true, or `None`
    /// on timeout. The message is attached to the process heap.
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn receive(
        &mut self,
        mut matches: impl FnMut(Eterm) -> bool,
        timeout: Option<std::time::Duration>,
    ) -> Option<Eterm> {
        let deadline = timeout
            .map(|d| d.as_millis().min(i64::MAX as u128) as i64)
            .unwrap_or(-1);
        use crate::asm_ctx::{drive, Step};
        let ctx = self.process().ctx_ptr();
        let step = |_| loop {
            crate::scheduler::fetch_signals(self.process());
            self.check_kill();
            let p = self.process();
            while let Some(m) = p.mbox.peek() {
                if p.shared().prio_hint.load(Ordering::Relaxed) != 0 {
                    // A priority message arrived mid-scan: insert it (it is examined next).
                    crate::scheduler::fetch_signals(p);
                    p.mbox.reset_to_priority();
                    continue;
                }
                if matches(m) {
                    return Step::Done(Some(crate::scheduler::recv_remove(p)));
                }
                p.mbox.advance();
            }
            match crate::scheduler::recv_wait_body(p, deadline) {
                0 => return Step::Done(None),
                1 => continue,
                _ => return Step::Suspend,
            }
        };
        unsafe { drive(ctx, None, step) }
    }
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn receive_any(&mut self, timeout: Option<std::time::Duration>) -> Option<Eterm> {
        self.receive(|_| true, timeout)
    }

    /// Like the port receiver, return on an exit instead of unwinding the body.
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn receive_any_or_exit(&mut self) -> Option<Eterm> {
        use crate::asm_ctx::{drive, Step};
        let ctx = self.process().ctx_ptr();
        let step = |_| {
            let p = self.process();
            crate::scheduler::fetch_signals(p);
            if p.pending_exit.is_some() {
                Step::Done(None)
            } else if p.mbox.peek().is_some() {
                Step::Done(Some(crate::scheduler::recv_remove(p)))
            } else {
                p.yield_reason = Y_WAIT;
                Step::Suspend
            }
        };
        unsafe { drive(ctx, None, step) }
    }

    // ---- process management ----
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn spawn(&mut self, f: impl FnOnce(&mut Proc) + Send + 'static) -> Eterm {
        crate::scheduler::spawn_rust(
            f,
            crate::scheduler::SpawnOpts::default(),
            Some(self.process()),
        )
    }
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn spawn_opt(
        &mut self,
        f: impl FnOnce(&mut Proc) + Send + 'static,
        opts: crate::scheduler::SpawnOpts,
    ) -> Eterm {
        crate::scheduler::spawn_rust(f, opts, Some(self.process()))
    }
    #[inline(never)]
    pub fn link(&mut self, pid: Eterm) {
        crate::scheduler::link(self.process(), pid);
    }
    #[inline(never)]
    pub fn unlink(&mut self, pid: Eterm) {
        crate::scheduler::unlink(self.process(), pid);
    }
    #[inline(never)]
    pub fn monitor(&mut self, pid: Eterm) -> Eterm {
        crate::scheduler::monitor(self.process(), pid)
    }
    #[inline(never)]
    pub fn trap_exit(&mut self, on: bool) -> bool {
        std::mem::replace(&mut self.process().trap_exit, on)
    }
    #[inline(never)]
    pub fn set_priority(&mut self, prio: Priority) {
        self.process().set_priority(prio);
    }
    /// `alias([priority])` / `alias()`.
    #[inline(never)]
    pub fn alias(&mut self, priority: bool) -> Eterm {
        crate::scheduler::alias(self.process(), priority, false)
    }
    /// Exits the calling process with `reason` (unwinds the Rust body).
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn exit(&mut self, reason: Eterm) -> ! {
        let p = self.process();
        p.pending_exit = PendingExit::Some(OwnedTerm::copy_of(reason));
        crate::scheduler::die_now(p)
    }
    /// `exit(Pid, Reason)`.
    #[inline(never)]
    pub fn exit_signal(&mut self, pid: Eterm, reason: Eterm) {
        crate::scheduler::send_exit(self.pid(), pid, reason, false);
    }
    #[inline(never)]
    pub fn register(&mut self, name: Eterm) -> bool {
        crate::scheduler::register_name(name, self.pid())
    }
    /// Runs `f` on a dirty scheduler thread (`io` selects the Dirty I/O pool); the process
    /// migrates there and back, normal schedulers keep running other processes meanwhile.
    #[inline(never)]
    pub fn run_dirty(
        &mut self,
        io: bool,
        f: impl FnOnce(&mut Process) -> u64 + Send + 'static,
    ) -> u64 {
        #[cfg(target_arch = "wasm32")]
        {
            let _ = io;
            f(self.process())
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let p = self.process();
            p.dirty = Some(DirtyCall::Job { io, work: Box::new(move |p| Ok(f(p))) });
            unsafe { crate::asm_ctx::suspend(p.ctx_ptr()) };
            let Some(DirtyCall::Done(result)) = self.process().dirty.take() else { unreachable!() };
            result.unwrap()
        }
    }
    /// Calls a registered BIF by `{Module, Function, Arity}`.
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(never)]
    pub fn call_bif(&mut self, m: &str, f: &str, args: &[Eterm]) -> Result<Eterm, crate::bif::Exc> {
        crate::bif::call_by_name(self, m, f, args)
    }
}

#[cfg(test)]
mod monitor_list_tests {
    use super::*;

    fn out(rid: u64) -> MonEntry {
        MonEntry::Out {
            ref_id: rid,
            target: Eterm::NIL,
            registered_name: None,
            tag: crate::atom!("DOWN"),
            priority: false,
        }
    }

    fn inbound(rid: u64) -> MonEntry {
        MonEntry::In {
            ref_id: rid,
            watcher: Eterm::NIL,
            priority: false,
        }
    }

    #[test]
    fn indexed_removal_matches_a_scan() {
        let n = 3 * MonitorList::INDEX_FROM as u64;
        let mut list = MonitorList::default();
        for rid in 0..n {
            list.push(out(rid));
            // An incoming monitor with the same number is never removed as outgoing.
            list.push(inbound(rid));
        }
        // Remove in creation order, then a few repeats and unknown refs.
        for rid in (0..n).step_by(2) {
            assert_eq!(list.remove_out(rid), Some(out(rid)));
            assert_eq!(list.remove_out(rid), None);
        }
        assert_eq!(list.remove_out(n + 1), None);
        list.push(out(n));
        assert_eq!(list.pop(), Some(out(n)));
        assert_eq!(list.remove_out(n), None);
        list.retain(|m| !matches!(m, MonEntry::In { ref_id, .. } if ref_id % 3 == 0));
        for rid in (1..n).step_by(2) {
            assert_eq!(list.remove_out(rid), Some(out(rid)));
        }
        assert!(list.iter().all(|m| matches!(m, MonEntry::In { .. })));
        assert_eq!(list.len(), (0..n).filter(|rid| rid % 3 != 0).count());
    }
}

#[cfg(test)]
mod frag_gc_limit_tests {
    use super::*;

    #[test]
    fn frag_gc_limit_caps_chunks_only_above_young_and_never_earlier_than_base() {
        // 1. Small heap (233 words): FRAG_GC_MAX_CHUNKS tiny chunks totaling <= young.words()
        //    do NOT trigger earlier than base (`backlog <= young.words()`).
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(1, Entry::Compiled(0), MIN_HEAP_SIZE, stack);
        assert_eq!(p.heap.young.words(), MIN_HEAP_SIZE);
        assert_eq!(p.frag_gc_limit(), Process::FRAG_GC_MIN_WORDS);
        for _ in 0..Process::FRAG_GC_MAX_CHUNKS {
            let mut frag = HeapFrag::with_capacity(4);
            let _ = frag.alloc_words(2);
            p.attach_frag(frag);
        }
        assert!(p.heap.frag_words <= p.heap.young.words());
        assert!(
            !p.frag_gc_due(),
            "chunk cap must not trigger GC while backlog <= young.words()"
        );

        // Once backlog exceeds young.words() with >= FRAG_GC_MAX_CHUNKS, GC triggers.
        let mut extra = HeapFrag::with_capacity(128);
        let _ = extra.alloc_words(128);
        p.attach_frag(extra);
        assert!(p.heap.frag_words > p.heap.young.words());
        assert!(p.frag_gc_due());

        // 2. Large heap (4096 words): 32 chunks of 32 words (1024 <= 4096) never trigger
        //    earlier than base, avoiding `adapt_young_target` escalation on high-rate actors.
        let stack_lg = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut large = Process::new(2, Entry::Compiled(0), 4096, stack_lg);
        assert!(large.heap.young.words() >= 4096);
        for _ in 0..(Process::FRAG_GC_MAX_CHUNKS * 2) {
            let mut frag = HeapFrag::with_capacity(32);
            let _ = frag.alloc_words(32);
            large.attach_frag(frag);
        }
        assert!(large.heap.frag_words <= large.heap.young.words());
        assert!(
            !large.frag_gc_due(),
            "large-heap actor must not collect earlier than base"
        );
    }

    #[test]
    fn frag_gc_limit_preserves_base_survival_under_max_heap_size() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(3, Entry::Compiled(0), MIN_HEAP_SIZE, stack);
        let _ = crate::max_heap::process_flag(&mut p, Eterm::small(1024)).unwrap();
        assert_eq!(p.frag_gc_limit(), p.heap.young.words());

        // Stream 60-word message fragments until GC triggers; with `max_heap_size = 1024`,
        // GC must trigger at base threshold (~240..300 words) so `allow_collection` keeps
        // the process alive instead of killing it at ~540 words.
        let mut triggered_at = 0;
        for _ in 0..10 {
            let mut frag = HeapFrag::with_capacity(60);
            let _ = frag.alloc_words(60);
            p.attach_frag(frag);
            if p.frag_gc_due() {
                triggered_at = p.heap.frag_words;
                break;
            }
        }
        assert!(
            (234..=300).contains(&triggered_at),
            "expected GC trigger near base 233-word threshold, got {triggered_at}"
        );
        assert!(
            p.max_heap.allow_collection(&mut p, MIN_HEAP_SIZE),
            "process under max_heap_size=1024 must survive collection"
        );
        assert!(p.pending_exit.is_none());
    }
}

#[cfg(test)]
mod trap_tests {
    use super::*;

    fn process() -> Process {
        Process::new(1, Entry::Compiled(0), MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024))
    }

    fn trap(bif: usize, state: impl std::any::Any + Send) -> Trap {
        Trap {
            bif,
            state: Box::new(state),
        }
    }

    #[test]
    fn a_continuation_is_taken_by_its_bif_and_left_for_another() {
        let mut p = process();
        p.put_trap(trap(7, 41u32));
        assert!(p.take_trap_state::<u32>(8).is_none(), "another BIF leaves it");
        assert_eq!(p.take_trap_state::<u32>(7).map(|s| *s), Some(41));
        assert!(p.trap.is_none());
        assert!(p.take_trap_state::<u32>(7).is_none());
    }

    #[test]
    #[should_panic(expected = "has another state type")]
    fn a_continuation_of_another_type_is_fail_stop() {
        let mut p = process();
        p.put_trap(trap(7, 41u32));
        let _ = p.take_trap_state::<u64>(7);
    }

    #[test]
    #[should_panic(expected = "already pending")]
    fn a_second_pending_continuation_is_fail_stop() {
        let mut p = process();
        p.put_trap(trap(7, 1u32));
        p.put_trap(trap(8, 2u32));
    }
}
