#![no_std]
#![forbid(unsafe_code)]

//! Wire layouts and execution contracts shared by the Wasm backend, runtime and host.

use core::mem::{offset_of, size_of};

/// No live compiled frame, including at entry to an idle runtime service.
pub const SITE_NONE: u32 = 0;
/// The bottom frame of a process stack.
pub const SITE_ROOT: u32 = u32::MAX;
/// A synthetic frame linking two stack chunks.
pub const SITE_CHUNK_LINK: u32 = u32::MAX - 1;

/// Minor-GC cache bit in the frame header. Publishing a new call site clears
/// it. A marked frame and its ancestors have no young roots.
pub const SITE_OLD_ROOTS: u32 = 1 << 31;
pub const MAX_SITE_ID: u32 = SITE_OLD_ROOTS - 3;

pub const fn site_id(word: u32) -> u32 {
    if word >= SITE_CHUNK_LINK {
        word
    } else {
        word & !SITE_OLD_ROOTS
    }
}

/// The first eight bytes of a frame at a call site.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameHeader {
    pub continuation: u32,
    pub site: u32,
}

/// A synthetic frame at the top of every stack chunk after the first.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChunkLink {
    pub header: FrameHeader,
    pub prev_sp: u32,
    pub reserved: u32,
}

/// A GC root in a frame, with a byte offset from the current stack pointer.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RootDesc {
    pub byte_offset: u32,
    pub kind: u32,
}

/// Root-kind values are shared with the native runtime's precise walker.
pub const ROOT_TAGGED_TERM: u32 = 0;
pub const ROOT_RAW_HEAP_PTR: u32 = 1;
pub const ROOT_BINARY_MATCH_BASE: u32 = 2;

#[repr(transparent)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SiteFlags(pub u32);

/// The resolver must finish before the current frame is popped.
pub const SITE_FLAG_TAIL: SiteFlags = SiteFlags(1 << 0);
/// A synchronous raise discards this frame without reading any of its roots.
pub const SITE_FLAG_DEAD_FRAME: SiteFlags = SiteFlags(1 << 1);

impl SiteFlags {
    /// Above the two control bits, a one-based index into the return table.
    pub fn caller(index: u32) -> Self {
        assert!(index < (1 << 30));
        Self(index << 2)
    }

    pub const fn return_index(self) -> u32 {
        self.0 >> 2
    }

    pub const fn contains(self, flag: Self) -> bool {
        self.0 & flag.0 == flag.0
    }
}

/// The Wasm program reuses the native descriptor's word layout. Its
/// `code_start` points to a table of `u32` x-entry indices (the count is
/// in `text_len`), indexed by ordinal, with entry zero reserved. The
/// descriptor's `entry` and `xret` are ordinals too.
///
/// `stackmap_table` points to a [`SiteTableHeader`] followed by site records
/// and sorted module atom ids. `pcln_table` points to a [`RootTableHeader`]
/// followed by root records and then return descriptors. Both tables start at eight-byte boundaries.
pub const SYM_XENTRY_TABLE: &str = "beamc_xentry_table";

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SiteTableHeader {
    /// Number of SiteDesc records. Record zero describes site 1.
    pub site_count: u32,
    pub module_count: u32,
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RootTableHeader {
    pub root_count: u32,
    pub return_count: u32,
}

/// A suspended caller's typed return path. Root offsets address the saved
/// results (one u64 slot per value), independently of the caller's spills.
#[repr(C)]
pub struct ReturnDesc {
    pub mark: u32,
    pub resume: u32,
    pub slots: u32,
    pub first_root: u32,
    pub root_count: u32,
}

/// Stack walk and source location information for a compiled call site.
/// `first_root..first_root + root_count` indexes the program's root table.
#[repr(C)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SiteDesc {
    pub frame_bytes: u32,
    pub flags: SiteFlags,
    pub first_root: u32,
    pub root_count: u32,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u32,
    pub line: u32,
}

const _: () = {
    assert!(size_of::<FrameHeader>() == 8);
    assert!(offset_of!(FrameHeader, continuation) == 0);
    assert!(offset_of!(FrameHeader, site) == 4);
    assert!(size_of::<ChunkLink>() == 16);
    assert!(offset_of!(ChunkLink, header) == 0);
    assert!(offset_of!(ChunkLink, prev_sp) == 8);
    assert!(offset_of!(ChunkLink, reserved) == 12);
    assert!(size_of::<RootDesc>() == 8);
    assert!(offset_of!(RootDesc, byte_offset) == 0);
    assert!(offset_of!(RootDesc, kind) == 4);
    assert!(size_of::<SiteFlags>() == 4);
    assert!(size_of::<SiteTableHeader>() == 8);
    assert!(offset_of!(SiteTableHeader, site_count) == 0);
    assert!(offset_of!(SiteTableHeader, module_count) == 4);
    assert!(size_of::<RootTableHeader>() == 8);
    assert!(offset_of!(RootTableHeader, root_count) == 0);
    assert!(offset_of!(RootTableHeader, return_count) == 4);
    assert!(size_of::<ReturnDesc>() == 20);
    assert!(offset_of!(ReturnDesc, mark) == 0);
    assert!(offset_of!(ReturnDesc, resume) == 4);
    assert!(offset_of!(ReturnDesc, slots) == 8);
    assert!(offset_of!(ReturnDesc, first_root) == 12);
    assert!(offset_of!(ReturnDesc, root_count) == 16);
    assert!(size_of::<SiteDesc>() == 32);
    assert!(offset_of!(SiteDesc, frame_bytes) == 0);
    assert!(offset_of!(SiteDesc, flags) == 4);
    assert!(offset_of!(SiteDesc, first_root) == 8);
    assert!(offset_of!(SiteDesc, root_count) == 12);
    assert!(offset_of!(SiteDesc, mod_atom) == 16);
    assert!(offset_of!(SiteDesc, fun_atom) == 20);
    assert!(offset_of!(SiteDesc, arity) == 24);
    assert!(offset_of!(SiteDesc, line) == 28);
};

/// The calling convention for a compiled call into the runtime.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HelperClass {
    /// No GC, exception or suspension. Does not touch heap_top or reds_left.
    /// The caller need not publish its stack or synchronize those fields.
    Leaf,
    /// May GC, raise or exit. The caller must publish its stack.
    Safepoint,
    /// May also suspend. The caller must publish a resumable continuation.
    Suspend,
}

macro_rules! helpers {
    ($($helper:ident => $class:ident),+ $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum Helper { $($helper),+ }

        impl Helper {
            pub const fn class(self) -> HelperClass {
                match self { $(Self::$helper => HelperClass::$class),+ }
            }
        }
    };
}

helpers! {
    Compare => Leaf,
    EqExact => Leaf,
    BifLeaf => Leaf,
    TypeTest => Leaf,
    GcAlloc => Safepoint,
    StackGrow => Safepoint,
    Raise => Safepoint,
    BuildStacktrace => Safepoint,
    Prim => Safepoint,
    MakeFun => Safepoint,
    Send => Suspend,
    RecvPeek => Safepoint,
    RecvNext => Safepoint,
    RecvRemove => Safepoint,
    RecvMarkerReserve => Safepoint,
    RecvMarkerBind => Safepoint,
    RecvMarkerUse => Safepoint,
    RecvMarkerClear => Safepoint,
    BifAdd => Safepoint,
    BifSub => Safepoint,
    BifMul => Safepoint,
    BifIntDiv => Safepoint,
    BifRem => Safepoint,
    BifFDiv => Safepoint,
    InlineBif => Safepoint,
    MapGet => Safepoint,
    MapPut => Safepoint,
    RecordGet => Safepoint,
    RecordPut => Safepoint,
    RecordMake => Safepoint,
    BsCreate => Safepoint,
    BsStartMatch => Safepoint,
    BsMatch => Safepoint,
    Yield => Suspend,
    RecvWait => Suspend,
    ApplyMfa => Suspend,
    ApplyFun => Suspend,
    CallBif => Suspend,
}

/// Statically admitted BIFs for the leaf-first direct call protocol.
#[derive(Clone, Copy)]
pub enum BifLeaf {
    Get,
    Put,
    Erase,
    EqExact,
    NeExact,
    Length,
    IsProcessAlive,
    IsAtom,
    IsBinary,
    IsBoolean,
    IsInteger,
    IsList,
    IsMap,
    IsNumber,
    IsPid,
    IsReference,
    IsTuple,
}

impl BifLeaf {
    pub const fn from_mfa(module: &str, function: &str, arity: u8) -> Option<Self> {
        match (module.as_bytes(), function.as_bytes(), arity) {
            (b"erlang", b"get", 1) => Some(Self::Get),
            (b"erlang", b"put", 2) => Some(Self::Put),
            (b"erlang", b"erase", 1) => Some(Self::Erase),
            (b"erlang", b"=:=", 2) => Some(Self::EqExact),
            (b"erlang", b"=/=", 2) => Some(Self::NeExact),
            (b"erlang", b"length", 1) => Some(Self::Length),
            (b"erlang", b"is_process_alive", 1) => Some(Self::IsProcessAlive),
            (b"erlang", b"is_atom", 1) => Some(Self::IsAtom),
            (b"erlang", b"is_binary", 1) => Some(Self::IsBinary),
            (b"erlang", b"is_boolean", 1) => Some(Self::IsBoolean),
            (b"erlang", b"is_integer", 1) => Some(Self::IsInteger),
            (b"erlang", b"is_list", 1) => Some(Self::IsList),
            (b"erlang", b"is_map", 1) => Some(Self::IsMap),
            (b"erlang", b"is_number", 1) => Some(Self::IsNumber),
            (b"erlang", b"is_pid", 1) => Some(Self::IsPid),
            (b"erlang", b"is_reference", 1) => Some(Self::IsReference),
            (b"erlang", b"is_tuple", 1) => Some(Self::IsTuple),
            _ => None,
        }
    }
}

/// Status returned by a compiled Wasm x-entry or continuation.
pub const EXEC_RETURNED: i32 = 0;
pub const EXEC_SUSPENDED: i32 = 1;

/// Helper result instructing compiled code to return EXEC_SUSPENDED.
pub const BLOCK: u64 = u64::MAX - 1;

/// Reactor status values. Pointer-returning alloc uses null on error and the
/// step export returns STEP_ERROR as all ones (an otherwise invalid tag).
pub const HOST_OK: i32 = 0;
pub const HOST_ERROR: i32 = -1;
pub const HOST_REENTRANT: i32 = -2;
/// Returned by the [`HOST_PORT_COMMAND`] import: the host took none of the payload because
/// its budget for this step is spent. The runtime queues the command and sends it again in
/// a later step. A host never answers it to the first `port_command` of a step, so every
/// step sends at least one command. Hosts that never return it, and runtimes that read it
/// as a failure (`eio`), need no other agreement.
pub const HOST_BUSY: i32 = 1;
pub const STEP_ERROR: u64 = u64::MAX;

pub const STRESS_GC: u32 = 1 << 0;
pub const STRESS_REDS: u32 = 1 << 1;
pub const STRESS_STACK: u32 = 1 << 2;

pub const MORE_WORK: u8 = 0;
pub const WAIT_TIMER: u8 = 1;
pub const IDLE: u8 = 2;
pub const EXITED: u8 = 3;

/// Encoded reactor step result. The high 56 bits are an unsigned timer
/// delay in milliseconds or a sign-extended exit code, depending on the tag.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StepResult(u64);

const _: () = assert!(size_of::<StepResult>() == 8);

impl StepResult {
    pub const MAX_DELAY_MS: u64 = u64::MAX >> 8;

    pub const fn more_work() -> Self {
        Self(MORE_WORK as u64)
    }

    pub const fn wait_timer(delay_ms: u64) -> Self {
        let delay = if delay_ms > Self::MAX_DELAY_MS {
            Self::MAX_DELAY_MS
        } else {
            delay_ms
        };
        Self((delay << 8) | WAIT_TIMER as u64)
    }

    pub const fn idle() -> Self {
        Self(IDLE as u64)
    }

    pub const fn exited(code: i32) -> Self {
        Self(((code as i64 as u64) << 8) | EXITED as u64)
    }

    pub const fn from_bits(bits: u64) -> Self {
        Self(bits)
    }

    pub const fn to_bits(self) -> u64 {
        self.0
    }

    pub const fn tag(self) -> u8 {
        self.0 as u8
    }

    pub const fn delay_ms(self) -> Option<u64> {
        if self.tag() == WAIT_TIMER {
            Some(self.0 >> 8)
        } else {
            None
        }
    }

    pub const fn exit_code(self) -> Option<i32> {
        if self.tag() == EXITED {
            Some(((self.0 as i64) >> 8) as i32)
        } else {
            None
        }
    }
}

pub const SYM_INIT: &str = "beamrt_wasm_init";
pub const SYM_INIT_ARGV: &str = "beamrt_wasm_init_argv";
pub const SYM_STEP: &str = "beamrt_wasm_step";
pub const SYM_ALLOC: &str = "beamrt_wasm_alloc";
pub const SYM_FREE: &str = "beamrt_wasm_free";
pub const SYM_DELIVER: &str = "beamrt_wasm_deliver";
pub const SYM_EXIT_CODE: &str = "beamrt_wasm_exit_code";
pub const SYM_STACK_GROW: &str = "beamrt_wasm_stack_grow";
pub const SYM_STACK_GROW_DIRECT: &str = "beamrt_wasm_stack_grow_direct";
/// Pointer to the scheduler hook for a typed return.
pub const SYM_RETURN_MARK: &str = "beamrt_wasm_return_mark";
/// Leaf helper. Restores the stack bound without touching heap_top or reds_left.
pub const SYM_STACK_SHRINK: &str = "beamrt_wasm_stack_shrink";
pub const SYM_TYPE_TEST: &str = "beamrt_wasm_type_test";
pub const SYM_SET_STRESS: &str = "beamrt_wasm_set_stress";
/// Export `(seed: i64) -> i32` of both Wasm targets. A nonzero seed makes the scheduler draw its
/// choices from a generator seeded by it (`docs/wasm-host-contract.md`); zero restores the
/// default order.
pub const SYM_SET_SCHEDULE_SEED: &str = "beamrt_wasm_set_schedule_seed";

/// Export `() -> u32` of both Wasm targets: the address of the runtime's [`FatalBlock`].
/// After the instance traps (`step` or `_start` throws), the host calls it once: a block whose
/// `magic` is [`FATAL_MAGIC`] says why the instance ended; any other value, an unknown trap
/// (a guest panic, for one). Optional: programs linked before it have no such export.
pub const SYM_FATAL: &str = "beamrt_wasm_fatal";
/// [`FatalBlock::magic`] of a recorded fatal reason.
pub const FATAL_MAGIC: u32 = 0xBEA7_FA7A;
/// [`FatalBlock::kind`]: the runtime could not allocate memory (`requested` bytes, with a
/// linear memory of `memory` bytes). Values other than these two are reserved.
pub const FATAL_OUT_OF_MEMORY: u32 = 1;
/// [`FatalBlock::kind`]: a runtime invariant failed (a bug in the runtime): a collection left
/// fewer free words than the heap check that asked for it (`requested`: the bytes needed).
pub const FATAL_INTERNAL_ERROR: u32 = 2;

/// Why the instance ended, written right before the trap. Little-endian `u32`s.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FatalBlock {
    pub magic: u32,
    pub kind: u32,
    /// Bytes requested, `u32::MAX` if more.
    pub requested: u32,
    /// Linear memory size in bytes when it happened, `u32::MAX` if more.
    pub memory: u32,
}

const _: () = {
    assert!(size_of::<FatalBlock>() == 16);
    assert!(offset_of!(FatalBlock, magic) == 0);
    assert!(offset_of!(FatalBlock, kind) == 4);
    assert!(offset_of!(FatalBlock, requested) == 8);
    assert!(offset_of!(FatalBlock, memory) == 12);
};

/// Reactor host ABI version, returned by [`SYM_ABI_VERSION`].
pub const HOST_ABI_VERSION: i32 = 3;
/// Reactor export `() -> i32` returning [`HOST_ABI_VERSION`].
pub const SYM_ABI_VERSION: &str = "beamrt_wasm_abi_version";
/// Reactor export `(port: i64, reason: i32) -> i32`. Called between steps, it
/// ends a host port with a [`HostReason`] code: zero like a normal ERTS
/// `driver_exit`, any other code like `driver_failure_posix`.
pub const SYM_PORT_EXIT: &str = "beamrt_wasm_port_exit";
/// Reactor export `(ptr: i32, key_len: i32, value_len: i32) -> i32`. Sets the
/// variable named by the first `key_len` bytes of an allocated buffer to the
/// next `value_len` bytes, or unsets it when `value_len` is -1.
pub const SYM_SETENV: &str = "beamrt_wasm_setenv";

pub const HOST_MODULE: &str = "beamrt_host";
pub const HOST_MONOTONIC_MS: &str = "monotonic_ms";
pub const HOST_SYSTEM_TIME_MS: &str = "system_time_ms";
pub const HOST_WRITE: &str = "write";
/// Reactor import `(port: i64, ptr: i32, len: i32) -> i32`. The port is a
/// tagged term. Returning HOST_OK accepts the payload; the host may deliver
/// a reply to that term after the current step returns. [`HOST_BUSY`] takes none of it
/// for now; any other value refuses it for good (`eio`).
pub const HOST_PORT_COMMAND: &str = "port_command";
/// Reactor import `(port: i64, name_ptr: i32, name_len: i32) -> i32`, called
/// before a `{host, Name}` port exists. Zero admits it; any other value is a
/// [`HostReason`] code that `open_port/2` raises as `error:Reason`.
pub const HOST_PORT_OPEN: &str = "port_open";
/// Reactor import `(port: i64)`, called once when guest code or the exit of a
/// linked process closes an admitted host port. A host `SYM_PORT_EXIT` does not call it.
pub const HOST_PORT_CLOSED: &str = "port_closed";
/// Reactor import `(ptr: i32, len: i32) -> i32` filling the range with
/// cryptographically secure random bytes. A nonzero result is a failure.
pub const HOST_RANDOM_BYTES: &str = "random_bytes";

/// Reactor export `(fd: i32, events: i32) -> i32`. Called between steps, it reports that a
/// socket is ready for what the runtime watches it for ([`HOST_SOCKET_WATCH`]).
pub const SYM_SOCKET_READY: &str = "beamrt_wasm_socket_ready";
/// Reactor imports of the `inet` driver, answering a count or descriptor, or a negated errno
/// (the WASI numbers).
pub const HOST_SOCKETS: [&str; 13] = [
    "socket_lookup",
    "socket_open",
    "socket_bind",
    "socket_listen",
    "socket_accept",
    "socket_connect",
    "socket_connect_result",
    "socket_name",
    "socket_send",
    "socket_recv",
    "socket_shutdown",
    HOST_SOCKET_WATCH,
    "socket_close",
];
/// Reactor import `(fd: i32, events: i32)`: the mask replaces what the runtime waits for.
pub const HOST_SOCKET_WATCH: &str = "socket_watch";
pub const SOCKET_READABLE: i32 = 1;
pub const SOCKET_WRITABLE: i32 = 2;
/// An address given to or taken from the socket imports: the family (4 or 6), the port and the
/// IP address in network order (7 bytes for IPv4).
pub const SOCKET_ADDRESS_BYTES: usize = 19;

/// Reasons exchanged by `port_open` and `beamrt_wasm_port_exit`. The guest
/// sees the atom of the same name. Unknown codes mean `eio`.
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostReason {
    Normal = 0,
    Eio = 1,
    Enoent = 2,
    Eacces = 3,
    Enotsup = 4,
    Enomem = 5,
    Emfile = 6,
    Econnrefused = 7,
    Econnreset = 8,
    Etimedout = 9,
    Epipe = 10,
}

impl HostReason {
    pub const ALL: [Self; 11] = [
        Self::Normal,
        Self::Eio,
        Self::Enoent,
        Self::Eacces,
        Self::Enotsup,
        Self::Enomem,
        Self::Emfile,
        Self::Econnrefused,
        Self::Econnreset,
        Self::Etimedout,
        Self::Epipe,
    ];

    pub const fn from_code(code: i32) -> Self {
        if code >= 0 && (code as usize) < Self::ALL.len() {
            Self::ALL[code as usize]
        } else {
            Self::Eio
        }
    }

    pub const fn code(self) -> i32 {
        self as i32
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::Eio => "eio",
            Self::Enoent => "enoent",
            Self::Eacces => "eacces",
            Self::Enotsup => "enotsup",
            Self::Enomem => "enomem",
            Self::Emfile => "emfile",
            Self::Econnrefused => "econnrefused",
            Self::Econnreset => "econnreset",
            Self::Etimedout => "etimedout",
            Self::Epipe => "epipe",
        }
    }
}

/// The `crypto` functions both Wasm runtimes implement as BIFs (`beamrt`'s `WASM_BIFS`).
/// Any other `crypto:F/A` raises `undef` in a Wasm program, so the driver lists such calls
/// at link time. A const assertion in `beamrt`'s `bif.rs` locks the runtime table to it.
pub const WASM_CRYPTO_BIFS: [(&str, u8); 11] = [
    ("hash", 2),
    ("hash_init", 1),
    ("hash_update", 2),
    ("hash_final", 1),
    ("mac", 4),
    ("hash_equals", 2),
    ("strong_rand_bytes", 1),
    ("exor", 2),
    ("generate_key", 2),
    ("sign", 4),
    ("verify", 5),
];

/// Layout of the runtime's inline stack binary-match state, including its GC root.
pub const MATCH_STATE_BYTES: u32 = 32;
pub const MATCH_STATE_BASE: u32 = 8;
pub const MATCH_STATE_POSITION: u32 = 16;
pub const MATCH_STATE_END: u32 = 24;

pub const SYM_STRESS_FLAGS: &str = "beamrt_wasm_stress_flags";
pub const SYM_CALL_BIF_DIRECT: &str = "beamrt_call_bif_direct";
/// Same arguments as SYM_CALL_BIF_DIRECT. Zero asks the caller to retry at a
/// safepoint. A zero return must leave the process state unchanged.
pub const SYM_BIF_LEAF: &str = "beamrt_wasm_bif_leaf";
pub const SYM_INLINE_BIF: &str = "beamrt_wasm_inline_bif";
/// Leaf helper. Reserves scratch roots outside the BEAM heap.
pub const SYM_GC_ROOTS: &str = "beamrt_wasm_gc_roots";
pub const SYM_GC_WITH_ROOTS: &str = "beamrt_wasm_gc_with_roots";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn step_result_wire_format() {
        assert_eq!(StepResult::more_work().to_bits(), u64::from(MORE_WORK));
        assert_eq!(StepResult::idle().to_bits(), u64::from(IDLE));
        let timer = StepResult::wait_timer((1u64 << 32) + 1);
        assert_eq!(
            timer.to_bits(),
            (1u64 << 40) | (1 << 8) | u64::from(WAIT_TIMER)
        );
        assert_eq!(
            StepResult::from_bits(timer.to_bits()).delay_ms(),
            Some((1 << 32) + 1)
        );
        assert_eq!(
            StepResult::wait_timer(u64::MAX).delay_ms(),
            Some(StepResult::MAX_DELAY_MS)
        );
        for code in [i32::MIN, -1, 0, 1, i32::MAX] {
            let result = StepResult::exited(code);
            assert_eq!(result.tag(), EXITED);
            assert_eq!(result.exit_code(), Some(code));
            assert_eq!(result.delay_ms(), None);
        }
    }

    #[test]
    fn host_reason_codes() {
        for (index, reason) in HostReason::ALL.into_iter().enumerate() {
            assert_eq!(reason.code(), index as i32);
            assert_eq!(HostReason::from_code(reason.code()), reason);
        }
        assert_eq!(HostReason::Normal.name(), "normal");
        assert_eq!(HostReason::Econnreset.code(), 8);
        for code in [-1, 11, i32::MIN, i32::MAX] {
            assert_eq!(HostReason::from_code(code), HostReason::Eio);
        }
    }
}
