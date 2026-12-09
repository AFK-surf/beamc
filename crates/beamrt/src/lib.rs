//! Soft real-time BEAM runtime (`beamrt`) for `beamc` AOT-compiled programs.
//!
//! ZERO bytecode interpreter, ZERO JIT: compiled native code calls the C-ABI helpers in
//! [`exports`]; everything else is Rust.
//!
//! * Track 4 (opus-runtime): [`term`], [`atom`], [`heap`], [`bignum`], [`binary`], [`map`],
//!   [`record`], [`process`], [`asm_ctx`], [`gc`], [`mailbox`], [`scheduler`], [`bif`],
//!   [`port`], [`exports`].
//! * Track 5 (opus-nif-dist-ets): `nif`, `ets`, `dist`.
//!
//! Soft real-time design: per-process isolated heaps with per-process generational copying
//! GC (no global stop-the-world), reduction-counted preemption (`CONTEXT_REDS` = 4000 per
//! slice; urgent processes are stolen across schedulers), tiny lazily-committed native
//! process stacks with a 3-instruction switch onto the scheduler OS stack for runtime code,
//! and dirty CPU/IO pools for blocking work.
#![allow(clippy::missing_safety_doc)]

mod abi_slot;
mod alloc_info;
pub mod asm_ctx;
pub mod atom;
pub mod bif;
pub mod bif_apps;
pub mod bif_ext;
mod bif_fast;
pub mod bignum;
pub mod binary;
mod closed_world_bifs;
mod code_reg;
mod ddll;
mod dirty;
pub mod dist;
mod erts_debug;
pub mod ets;
pub mod exports;
pub mod float_fmt;
pub mod gc;
pub mod heap;
mod io_poller;
pub mod mailbox;
pub mod map;
mod max_heap;
mod net;
pub mod nif;
pub mod nif_bridge;
mod on_load;
mod os_error;
mod os_signals;
mod otp_hash;
pub mod packet;
pub mod pad;
mod lazy_blocks;
mod pcln;
pub mod port;
pub mod prim;
mod prim_buffer;
mod prim_file;
mod prim_tty;
pub mod process;
mod process_request;
pub mod program;
pub mod re;
pub mod record;
pub mod scheduler;
mod scheduler_diag;
mod stackmap;
pub mod stdio;
mod sys;
mod system_logger;
pub mod term;
mod trace;
mod zlib;

pub use process::{Proc, ProcessCtx};
pub use scheduler::{runtime, spawn_and_wait, spawn_rust, SpawnOpts};
pub use term::Eterm;


// The Wasm ABI crate has no dependencies. Assert its root kinds match the
// existing precise walker where the runtime can see both contracts.
const _: () = {
    use beamc_core::abi::GcRootKind;
    use beamc_wasm_abi::{ROOT_BINARY_MATCH_BASE, ROOT_RAW_HEAP_PTR, ROOT_TAGGED_TERM};
    assert!(ROOT_TAGGED_TERM == GcRootKind::TaggedTerm as u32);
    assert!(ROOT_RAW_HEAP_PTR == GcRootKind::RawHeapPtr as u32);
    assert!(ROOT_BINARY_MATCH_BASE == GcRootKind::BinaryMatchBase as u32);
};
