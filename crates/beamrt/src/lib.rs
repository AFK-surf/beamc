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
mod account;
mod work;
mod alloc_info;
#[cfg(not(target_arch = "wasm32"))]
pub mod asm_ctx;
#[cfg(target_arch = "wasm32")]
#[path = "wasm/asm_ctx.rs"]
pub mod asm_ctx;
pub mod atom;
pub mod bif;
mod certified;
pub mod bif_apps;
pub mod bif_ext;
// Registered on Wasm only; native unit tests cover the digests.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
mod bif_crypto;
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
mod bif_mldsa;
mod bif_fast;
pub mod bignum;
pub mod binary;
mod bulk;
#[cfg(not(target_arch = "wasm32"))]
mod carrier;
mod closed_world_bifs;
mod code_reg;
mod ddll;
#[cfg(not(target_arch = "wasm32"))]
mod dirty;
#[cfg(not(target_arch = "wasm32"))]
pub mod dist;
#[cfg(target_arch = "wasm32")]
#[path = "sys/wasm/dist.rs"]
pub mod dist;
mod erts_debug;
pub mod fatal;
pub mod ets;
pub mod exports;
pub mod float_fmt;
mod float_round;
pub mod gc;
pub mod heap;
#[cfg(not(target_arch = "wasm32"))]
mod io_poller;
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
#[path = "sys/wasm/io_poller.rs"]
mod io_poller;
pub mod mailbox;
pub mod map;
mod max_heap;
#[cfg(not(target_arch = "wasm32"))]
mod net;
#[cfg(target_os = "wasi")]
#[path = "sys/wasm/net.rs"]
mod net;
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
#[path = "sys/wasm/socket.rs"]
mod net;
pub mod nif;
pub mod nif_bridge;
mod on_load;
mod os_error;
#[cfg(any(target_arch = "wasm32", test))]
mod os_signal_names;
#[cfg(not(target_arch = "wasm32"))]
mod os_signals;
#[cfg(target_arch = "wasm32")]
#[path = "sys/wasm/os_signals.rs"]
mod os_signals;
mod otp_hash;
pub mod packet;
pub mod pad;
#[cfg(not(target_arch = "wasm32"))]
#[doc(hidden)]
pub mod inflate_sites;
mod lazy_blocks;
#[cfg(not(target_arch = "wasm32"))]
mod pcln;
mod peer_index;
pub mod port;
pub mod prim;
mod erl_tracer;
mod prim_buffer;
mod prim_file;
mod prim_tty;
pub mod process;
mod process_request;
pub mod program;
pub mod re;
pub mod record;
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) mod rt_calls;
pub mod scheduler;
mod scope;
mod scheduler_diag;
#[cfg(not(target_arch = "wasm32"))]
mod stackmap;
pub mod stdio;
mod sys;
mod system_logger;
pub mod term;
mod trace;
#[cfg(target_arch = "wasm32")]
mod wasm;
#[cfg(target_arch = "wasm32")]
mod wasm_stack;
mod zlib;

pub use process::ProcessCtx;
#[cfg(any(test, feature = "test-process"))]
pub use process::Proc;
pub use scheduler::{runtime, SpawnOpts};
#[cfg(all(not(target_arch = "wasm32"), any(test, feature = "test-process")))]
pub use scheduler::{spawn_and_wait, spawn_rust};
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
