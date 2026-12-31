//! Frozen binary ABI contract shared by `beamc-core` (codegen) and `beamrt` (runtime).
//! Every constant here is bit-exact across x86-64 Linux, AArch64 Linux, and AArch64 macOS.

/// 64-bit tagged Eterm primary tags (low 2 bits).
pub const TAG_PRIMARY_MASK: u64 = 0x3;
pub const TAG_PRIMARY_HEADER: u64 = 0x0;
pub const TAG_PRIMARY_LIST: u64 = 0x1;
pub const TAG_PRIMARY_BOXED: u64 = 0x2;
pub const TAG_PRIMARY_IMMED: u64 = 0x3;

/// Immediate sub-tags.
pub const TAG_SMALL_MASK: u64 = 0xF;
pub const TAG_SMALL: u64 = 0xF;
pub const SMALL_SHIFT: u32 = 4;

pub const TAG_IMMED2_MASK: u64 = 0x3F;
pub const TAG_PID: u64 = 0x03;
pub const TAG_PORT: u64 = 0x07;
pub const TAG_ATOM: u64 = 0x0B;
pub const TAG_CATCH: u64 = 0x13;
pub const TERM_NIL: u64 = 0x1B;
pub const TERM_THE_NON_VALUE: u64 = 0x13;
pub const IMMED2_SHIFT: u32 = 6;

/// Boxed heap object header subtags (bits [5:2] of header word; bits [1:0] == 0b00).
pub const HDR_SUBTAG_MASK: u64 = 0x3C;
pub const HDR_ARITY_SHIFT: u32 = 6;
pub const HDR_TUPLE: u64 = 0x00 << 2;
pub const HDR_RESOURCE_BIN: u64 = 0x01 << 2;
pub const HDR_BIGNUM_POS: u64 = 0x02 << 2;
pub const HDR_BIGNUM_NEG: u64 = 0x03 << 2;
pub const HDR_REF: u64 = 0x04 << 2;
pub const HDR_FUN: u64 = 0x05 << 2;
pub const HDR_FLOAT: u64 = 0x06 << 2;
pub const HDR_EXPORT: u64 = 0x07 << 2;
pub const HDR_REFC_BIN: u64 = 0x08 << 2;
pub const HDR_HEAP_BIN: u64 = 0x09 << 2;
pub const HDR_SUB_BIN: u64 = 0x0A << 2;
pub const HDR_MAP: u64 = 0x0B << 2;
pub const HDR_NATIVE_RECORD: u64 = 0x0C << 2;
/// Native record object (OTP 29, EEP 79), self-describing:
/// `[hdr(HDR_NATIVE_RECORD, NATIVE_RECORD_FIXED_WORDS + 2n)][module][name][is_exported]
/// [field atoms in definition order..][values..]`. `is_exported` is the atom `true` or `false`;
/// a record's identity is (module, name, is_exported, field atoms in definition order).
pub const NATIVE_RECORD_MODULE_WORD: u64 = 0;
pub const NATIVE_RECORD_NAME_WORD: u64 = 1;
pub const NATIVE_RECORD_EXPORTED_WORD: u64 = 2;
/// Payload words before the field atoms (module, name, is_exported).
pub const NATIVE_RECORD_FIXED_WORDS: u64 = 3;
pub const HDR_EXT_PID: u64 = 0x0D << 2;
pub const HDR_EXT_PORT: u64 = 0x0E << 2;
pub const HDR_EXT_REF: u64 = 0x0F << 2;

/// Well-known pre-assigned Atom IDs (must match `beamrt::term` initial atom table).
pub const ATOM_FALSE: u32 = 0;
pub const ATOM_TRUE: u32 = 1;
pub const ATOM_OK: u32 = 2;
pub const ATOM_ERROR: u32 = 3;
pub const ATOM_UNDEFINED: u32 = 4;
pub const ATOM_BADARG: u32 = 5;
pub const ATOM_BADARITH: u32 = 6;
pub const ATOM_BADMATCH: u32 = 7;
pub const ATOM_FUNCTION_CLAUSE: u32 = 8;
pub const ATOM_CASE_CLAUSE: u32 = 9;
pub const ATOM_IF_CLAUSE: u32 = 10;
pub const ATOM_UNDEF: u32 = 11;
pub const ATOM_BADARITY: u32 = 12;
pub const ATOM_BADFUN: u32 = 13;
pub const ATOM_BADMAP: u32 = 14;
pub const ATOM_BADKEY: u32 = 15;
pub const ATOM_BADRECORD: u32 = 16;
pub const ATOM_SYSTEM_LIMIT: u32 = 17;
pub const ATOM_NORMAL: u32 = 18;
pub const ATOM_KILL: u32 = 19;
pub const ATOM_KILLED: u32 = 20;
pub const ATOM_EXIT: u32 = 21;
pub const ATOM_THROW: u32 = 22;
pub const ATOM_NIL: u32 = 23;
pub const ATOM_DYNAMIC_CODE_DISABLED: u32 = 24;
pub const WELL_KNOWN_ATOM_COUNT: u32 = 25;

pub const fn encode_small(val: i64) -> Option<u64> {
    let min: i64 = -(1i64 << 59);
    let max: i64 = (1i64 << 59) - 1;
    if val < min || val > max {
        None
    } else {
        Some(((val as u64) << SMALL_SHIFT) | TAG_SMALL)
    }
}

pub const fn encode_atom(atom_id: u32) -> u64 {
    ((atom_id as u64) << IMMED2_SHIFT) | TAG_ATOM
}

pub const fn make_header(subtag: u64, arity: u64) -> u64 {
    (arity << HDR_ARITY_SHIFT) | (subtag & HDR_SUBTAG_MASK) | TAG_PRIMARY_HEADER
}

/// Default process reduction budget per scheduler time slice (matches OTP 24–29).
pub const CONTEXT_REDS: i64 = 4000;

/// Frozen `#[repr(C)] ProcessCtx` byte offsets (verified by compile-time assertions in `beamrt`).
pub const CTX_OFF_HEAP_TOP: i32 = 0x00;
pub const CTX_OFF_HEAP_LIMIT: i32 = 0x08;
pub const CTX_OFF_STACK_LIMIT: i32 = 0x10;
pub const CTX_OFF_SCHED_OS_SP: i32 = 0x18;
pub const CTX_OFF_REDS_LEFT: i32 = 0x20;
pub const CTX_OFF_PID: i32 = 0x28;
pub const CTX_OFF_EXC_CLASS: i32 = 0x30;
pub const CTX_OFF_EXC_REASON: i32 = 0x38;
pub const CTX_OFF_EXC_TRACE: i32 = 0x40;
pub const CTX_OFF_CATCH_SP: i32 = 0x48;
pub const CTX_OFF_SAVED_PC: i32 = 0x50;
pub const CTX_OFF_SAVED_SP: i32 = 0x58;
pub const CTX_OFF_SCHEDULER_PTR: i32 = 0x60;
pub const CTX_OFF_X_REGS: i32 = 0x68;
pub const CTX_X_REG_COUNT: usize = 16;
/// F2 (Track 7B): `ProcessCtx.x_extra`, pointer to the process's lazily allocated x
/// register overflow buffer holding `x[CTX_X_REG_COUNT..CTX_X_MAX_ARGS]` (`x_extra[i - 16]`
/// is `x[i]`). Null until the process first touches an x register `>= 16`; compiled code
/// that needs it calls `beamrt_ensure_x_extra(ctx)` (returns the buffer address) first.
pub const CTX_OFF_X_EXTRA: i32 = 0x68 + (CTX_X_REG_COUNT as i32) * 8;
/// Size of the full x register file (BEAM: 255 arguments + free variables, plus one).
pub const CTX_X_MAX_ARGS: usize = 256;
/// Number of overflow x registers in the `x_extra` buffer.
pub const CTX_X_EXTRA_COUNT: usize = CTX_X_MAX_ARGS - CTX_X_REG_COUNT;
pub const CTX_SIZE_BYTES: usize = 0x68 + CTX_X_REG_COUNT * 8 + 8;

/// Exception class codes stored in `ProcessCtx.exc_class`.
pub const EXC_NONE: u64 = 0;
pub const EXC_THROW: u64 = 1;
pub const EXC_ERROR: u64 = 2;
pub const EXC_EXIT: u64 = 3;

/// Runtime helper C-ABI symbol names (without platform leading underscore; Mach-O prepends `_`).
pub const SYM_YIELD: &str = "beamrt_yield";
pub const SYM_GC_ALLOC: &str = "beamrt_gc_alloc";
pub const SYM_GROW_STACK: &str = "beamrt_grow_stack";
pub const SYM_RAISE: &str = "beamrt_raise";
pub const SYM_APPLY_MFA: &str = "beamrt_apply_mfa";
pub const SYM_APPLY_FUN: &str = "beamrt_apply_fun";
pub const SYM_MAKE_FUN: &str = "beamrt_make_fun";
pub const SYM_SEND: &str = "beamrt_send";
pub const SYM_RECV_PEEK: &str = "beamrt_recv_peek";
pub const SYM_RECV_WAIT: &str = "beamrt_recv_wait";
pub const SYM_RECV_REMOVE: &str = "beamrt_recv_remove";
pub const SYM_BIF_ADD: &str = "beamrt_bif_add";
pub const SYM_BIF_SUB: &str = "beamrt_bif_sub";
pub const SYM_BIF_MUL: &str = "beamrt_bif_mul";
pub const SYM_BIF_DIV: &str = "beamrt_bif_int_div";
pub const SYM_BIF_REM: &str = "beamrt_bif_rem";
pub const SYM_BIF_CMP: &str = "beamrt_bif_cmp";
pub const SYM_MAP_GET: &str = "beamrt_map_get";
pub const SYM_MAP_PUT: &str = "beamrt_map_put";
pub const SYM_RECORD_GET: &str = "beamrt_record_get";
pub const SYM_RECORD_PUT: &str = "beamrt_record_put";
pub const SYM_BS_MATCH: &str = "beamrt_bs_match";
pub const SYM_BS_CREATE: &str = "beamrt_bs_create";
pub const SYM_LOAD_NIF: &str = "beamrt_load_nif";
pub const SYM_ENTRY_MAIN: &str = "beamrt_entry_main";

// ---- Additive (Track 6A): helpers & tables shared by `mach.rs`/`encode` output and `beamrt` ----
/// Generic primitive helper `beamrt_prim(ctx, desc_index, nargs)`: operands in `x_regs`,
/// returns the boolean for test primitives, else 1 (results in `x_regs[0..]`) or 0
/// (exception pending). `desc_index` indexes `beamc_prim_table`.
pub const SYM_PRIM: &str = "beamrt_prim";
/// x-entry stub returning `ctx.x_regs[0]` (target of resolvers that executed a BIF/NIF).
pub const SYM_XRET: &str = "beamc_xret";
pub const SYM_RECV_NEXT: &str = "beamrt_recv_next";
pub const SYM_RECV_MARKER_RESERVE: &str = "beamrt_recv_marker_reserve";
pub const SYM_RECV_MARKER_BIND: &str = "beamrt_recv_marker_bind";
pub const SYM_RECV_MARKER_USE: &str = "beamrt_recv_marker_use";
pub const SYM_RECV_MARKER_CLEAR: &str = "beamrt_recv_marker_clear";
pub const SYM_CALL_BIF: &str = "beamrt_call_bif";
pub const SYM_BIF_LOOKUP: &str = "beamrt_bif_lookup";
pub const SYM_BIF_FDIV: &str = "beamrt_bif_fdiv";
pub const SYM_BIF_EQ_EXACT: &str = "beamrt_bif_eq_exact";
pub const SYM_BS_START_MATCH: &str = "beamrt_bs_start_match";
pub const SYM_RECORD_MAKE: &str = "beamrt_record_make";
pub const SYM_BUILD_STACKTRACE: &str = "beamrt_build_stacktrace";
pub const SYM_REGISTER_EXPORT: &str = "beamrt_register_export";
pub const SYM_REGISTER_ATOMS: &str = "beamrt_register_atoms";
/// F2 (Track 7B): `beamrt_ensure_x_extra(ctx) -> *mut u64`: allocates the process's x
/// register overflow buffer if needed, stores it in `ctx.x_extra` and returns it.
pub const SYM_ENSURE_X_EXTRA: &str = "beamrt_ensure_x_extra";

/// Compiled-program static tables (symbols defined by `encode`, read by `beamrt` at startup).
pub const SYM_CODE_START: &str = "beamc_code_start";
pub const SYM_ATOM_TABLE: &str = "beamc_atom_table";
pub const SYM_EXPORT_TABLE: &str = "beamc_export_table";
pub const SYM_RECORD_TABLE: &str = "beamc_record_table";
pub const SYM_STACKMAP_TABLE: &str = "beamc_stackmap_table";
pub const SYM_PCLN_TABLE: &str = "beamc_pcln_table";
pub const SYM_ON_LOAD_TABLE: &str = "beamc_on_load_table";
pub const SYM_PRIM_TABLE: &str = "beamc_prim_table";
pub const SYM_LITERALS: &str = "beamc_literals";

/// GC StackMap root classification (supports preemption inside unboxed workers).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum GcRootKind {
    TaggedTerm = 0,
    RawHeapPtr = 1,
    BinaryMatchBase = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum GcLocKind {
    PhysReg = 0,
    StackSlot = 1,
    /// Per-frame metadata root: `reg_or_slot` carries the `u8` bitmask of canonical
    /// callee-saved GPRs saved by this frame's prologue (x86-64: bits 0..3 = rbx/rbp/r12;
    /// AArch64: bits 0..7 = x19..x25).
    SavedCsrMask = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StackMapRoot {
    pub loc_kind: GcLocKind,
    pub root_kind: GcRootKind,
    pub reg_or_slot: i16,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackMapEntry {
    pub pc_offset: u32,
    pub frame_size: u16,
    pub roots: alloc::vec::Vec<StackMapRoot>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PclnEntry {
    pub pc_offset: u32,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub line: u32,
    pub inline_parent: i32,
}
