//! V2: CoreSSA IR & BEAM -> CoreSSA lifter (Track 1: opus-frontend).
//!
//! ## CoreSSA contract
//! - Block-parameter SSA: every `ValId` is defined exactly once (a block parameter or an
//!   instruction destination) and every use is dominated by its definition.
//! - `SsaFunction::blocks[0]` is the entry block; its parameters are the function arguments
//!   (`x0..x(arity-1)`), all `ValType::Term` under `CallConv::Boxed`.
//! - **Exceptional / failure edges** (`exc`, `fail`, `overflow`, `timeout_bb`) carry **no block
//!   arguments**: their target blocks have zero parameters. Such an edge leaves the block *in
//!   the middle*, after the instruction's operands are read and **before** its destinations are
//!   defined, so the target may only use values defined before that instruction.
//! - `exc: None` / `fail: None` on an operation that raises means the exception propagates
//!   out of the function to the caller. `exc: Some(b)` routes it to block `b`, where
//!   `PrimOp::GetException` (try) or `PrimOp::CatchValue` (catch) reads the exception.
//! - `Add`/`Sub`/`Mul` on `ValType::Term` with `overflow: None` is full Erlang arithmetic
//!   (bignum/badarith slow path, exception propagates to the caller). The lifter only emits
//!   them outside `try`/`catch` regions; inside, it emits `CallBif` with an `exc` edge.
//! - Tuple element indices (`TupleGet`, `PrimOp::TupleSetElement`, `PrimOp::UpdateRecord`) are
//!   **0-based** element positions (the header word is not counted).
//! - Atom ids are global ids into `SsaProgram::atom_table`; ids `0..WELL_KNOWN_ATOM_COUNT`
//!   are the frozen well-known atoms of `abi.rs` (names in `WELL_KNOWN_ATOM_NAMES`).
//! - Every CFG cycle passes through a `RedsCheck` (entry block + every DFS back-edge target).

// Aeneas-subset style: explicit `Vec::resize` initialisation, explicit comparisons and
// index loops are preferred over iterator/range helpers that Charon/Aeneas do not model.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_is_multiple_of,
    clippy::collapsible_match
)]

mod atoms;
pub mod bifs;
mod lift;
pub(crate) mod program;
pub use program::{check_narrow, lift_finish, lift_planned, lift_prepare, rebase_literals, LiftPlan};
pub use program::{
    narrow_report, NarrowReport, NARROW_FN_BIF, NARROW_FN_FALLTHROUGH, NARROW_FN_INSTR, NARROW_FN_LITERAL, NARROW_FN_RANGE, NARROW_FN_REGS,
    NARROW_MOD_ATOMS, NARROW_MOD_CODE, NARROW_MOD_CODE_LEN, NARROW_MOD_LITERALS, NARROW_MOD_NAME, NARROW_MOD_SCAN,
    NARROW_MOD_TABLES,
};
pub mod verify;

use crate::beam::BeamProgram;
use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

pub use {program::lift_prepare_with_on_load, verify::verify_function};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct FuncId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ValId(pub u32);

/// Value representation in CoreSSA / OptSSA.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValType {
    /// Generic 64-bit tagged BEAM term (`Eterm`).
    Term,
    /// Unboxed signed 64-bit integer (proven within fixnum or checked via overflow edge).
    I64,
    /// Unboxed IEEE-754 float64 (bit pattern in FP register).
    F64,
    /// Unboxed boolean (0 or 1).
    Bool,
    /// Direct heap pointer to a statically known tuple/record/binary layout.
    RawHeapPtr,
}

pub use crate::abi_names::WELL_KNOWN_ATOM_NAMES;

/*
* The former atom table occupied this space. Preserve the source locations
* of the SSA definitions below, which appear in the checked-in Lean output.






















*/

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SsaProgram {
    pub atom_table: Vec<String>,
    pub functions: Vec<SsaFunction>,
    /// `(module atom, function atom, arity, function)` for every exported function.
    pub exports: Vec<(u32, u32, u32, FuncId)>,
    // ---- Additive fields (Track 1) ----
    /// Program-wide literal pool (flat arena; children precede parents).
    /// `SsaInstr::ConstLiteral::lit` is the index of the literal's root node.
    pub literals: Vec<LitNode>,
    /// `-on_load` functions, in module order (run before the module's exports are callable).
    pub on_load: Vec<FuncId>,
    /// OTP 29 native record definitions (`Recs` chunks of all modules), for the static
    /// `RecordTable`, default field values on `PutRecord { create: true, .. }` and
    /// `records:get_definition/2` / `records:is_exported/1`.
    pub records: Vec<SsaRecordDef>,
}

/// One native record definition (EEP-79) lowered to global atoms and literal-pool nodes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaRecordDef {
    pub mod_atom: u32,
    pub name_atom: u32,
    pub exported: bool,
    pub field_atoms: Vec<u32>,
    /// Default value per field as a root node index into `SsaProgram::literals`
    /// (`None` = the field has no default and must be given on creation).
    pub field_defaults: Vec<Option<u32>>,
}

/// One node of the program literal pool. Child references are node indices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LitNode {
    /// Integer that fits the 60-bit small-integer immediate.
    Small(i64),
    /// Integer outside the small range: sign + little-endian magnitude (no trailing zeros).
    BigInt {
        negative: bool,
        magnitude_le: Vec<u8>,
    },
    Atom(u32),
    Nil,
    FloatBits(u64),
    Tuple(Vec<u32>),
    Cons {
        head: u32,
        tail: u32,
    },
    /// Bitstring of `bit_size` bits stored in `ceil(bit_size / 8)` bytes.
    Binary {
        bytes: Vec<u8>,
        bit_size: u64,
    },
    Map {
        keys: Vec<u32>,
        values: Vec<u32>,
    },
    ExternalFun {
        mod_atom: u32,
        fun_atom: u32,
        arity: u32,
    },
    NativeRecord {
        mod_atom: u32,
        name_atom: u32,
        exported: bool,
        field_atoms: Vec<u32>,
        values: Vec<u32>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallConv {
    /// Generic 64-bit tagged `Eterm` ABI (`f_boxed`).
    Boxed,
    /// Specialized unboxed worker ABI (`f_spec_k`).
    UnboxedWorker,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaFunction {
    pub id: FuncId,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub conv: CallConv,
    pub param_types: Vec<ValType>,
    pub ret_types: Vec<ValType>,
    pub blocks: Vec<SsaBlock>,
    pub val_types: Vec<ValType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaBlock {
    pub id: BlockId,
    pub params: Vec<ValId>,
    pub instrs: Vec<SsaInstr>,
    pub term: SsaTerm,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SsaInstr {
    /// Tagged small integer constant (`Term`).
    ConstSmall {
        dst: ValId,
        val: i64,
    },
    ConstAtom {
        dst: ValId,
        atom_id: u32,
    },
    ConstNil {
        dst: ValId,
    },
    /// Unboxed float constant (`F64`).
    ConstFloatBits {
        dst: ValId,
        bits: u64,
    },
    BoxI64 {
        dst: ValId,
        src: ValId,
    },
    UnboxI64 {
        dst: ValId,
        src: ValId,
        fail: BlockId,
    },
    Add {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        overflow: Option<BlockId>,
    },
    Sub {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        overflow: Option<BlockId>,
    },
    Mul {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        overflow: Option<BlockId>,
    },
    IntDiv {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        fail: BlockId,
    },
    IntRem {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        fail: BlockId,
    },
    CmpEq {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
    },
    CmpLt {
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
    },
    MakeTuple {
        dst: ValId,
        elems: Vec<ValId>,
        stack_alloc: bool,
    },
    /// `idx` is the 0-based element index.
    TupleGet {
        dst: ValId,
        tuple: ValId,
        idx: u32,
    },
    MakeCons {
        dst: ValId,
        head: ValId,
        tail: ValId,
    },
    ConsHead {
        dst: ValId,
        list: ValId,
    },
    ConsTail {
        dst: ValId,
        list: ValId,
    },
    CallDirect {
        dsts: Vec<ValId>,
        callee: FuncId,
        args: Vec<ValId>,
        exc: Option<BlockId>,
    },
    CallBif {
        dst: ValId,
        mod_atom: u32,
        fun_atom: u32,
        args: Vec<ValId>,
        exc: Option<BlockId>,
    },
    CallApply {
        dst: ValId,
        mod_val: ValId,
        fun_val: ValId,
        args: Vec<ValId>,
        exc: Option<BlockId>,
    },
    /// `pid ! msg`; `dst` = `msg`. Only emitted outside try/catch regions (inside, the lifter
    /// emits `CallBif erlang:'!'/2` with an `exc` edge because `Send` can raise `badarg`).
    Send {
        dst: ValId,
        pid: ValId,
        msg: ValId,
        move_unique: bool,
    },
    /// Peek the message at the receive save pointer: `has_msg: Bool`; `dst` is only meaningful
    /// when `has_msg` is true.
    RecvPeek {
        dst: ValId,
        has_msg: ValId,
    },
    /// Suspend until a new message arrives (then continue with the next instruction / the
    /// block's terminator), or until `timeout` expires (then go to `timeout_bb`, which has no
    /// parameters). `timeout: None` waits forever. Never raises: the timeout value has already
    /// been validated by `PrimOp::CheckTimeout`.
    RecvWait {
        timeout: Option<ValId>,
        timeout_bb: Option<BlockId>,
    },
    /// Remove the message at the save pointer and reset the save pointer.
    RecvRemove,
    RedsCheck {
        cost: u32,
    },
    /// Heap reservation request, in BEAM-layout words (tuples/conses/floats match `abi.rs`).
    HeapCheck {
        words: u32,
    },
    Line {
        line: u32,
    },
    // ---- Additive variants (Track 1) ----
    /// Constant from the program literal pool (`SsaProgram::literals[lit]` is the root node).
    ConstLiteral {
        dst: ValId,
        lit: u32,
    },
    /// Create a closure of local function `callee` capturing `free` (appended after the
    /// fun's user arguments when it is called; user arity = callee arity - `free.len()`).
    MakeFun {
        dst: ValId,
        callee: FuncId,
        free: Vec<ValId>,
    },
    /// Call a fun value: raises `badfun` / `badarity` like BEAM.
    CallFun {
        dst: ValId,
        fun_val: ValId,
        args: Vec<ValId>,
        exc: Option<BlockId>,
    },
    /// Primitive BEAM operation; see `PrimOp` for operand/result conventions. On failure
    /// (guard failure or exception) control goes to `fail` (a zero-parameter block); with
    /// `fail: None` an operation that can fail raises to the caller.
    Prim {
        dsts: Vec<ValId>,
        op: PrimOp,
        args: Vec<ValId>,
        fail: Option<BlockId>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SsaTerm {
    Return(Vec<ValId>),
    Jump {
        target: BlockId,
        args: Vec<ValId>,
    },
    Branch {
        cond: ValId,
        then_bb: BlockId,
        then_args: Vec<ValId>,
        else_bb: BlockId,
        else_args: Vec<ValId>,
    },
    TailCallDirect {
        callee: FuncId,
        args: Vec<ValId>,
    },
    /// Raise with a constant class (`abi::EXC_*`); propagates to the caller.
    Raise {
        class: u64,
        reason: ValId,
    },
    Unreachable,
    // ---- Additive variants (Track 1) ----
    /// Multi-way branch on `val` (`select_val` / `select_tuple_arity`).
    Switch {
        val: ValId,
        kind: SwitchKind,
        cases: Vec<SwitchCase>,
        default: BlockId,
        default_args: Vec<ValId>,
    },
    /// Tail call `M:F(Args)` with runtime-resolved module/function (unresolved MFA, `apply`).
    TailCallApply {
        mod_val: ValId,
        fun_val: ValId,
        args: Vec<ValId>,
    },
    /// Tail call of a fun value.
    TailCallFun {
        fun_val: ValId,
        args: Vec<ValId>,
    },
    /// Tail call of a runtime BIF (`erlang:apply/3` etc. must not grow the stack).
    TailCallBif {
        mod_atom: u32,
        fun_atom: u32,
        args: Vec<ValId>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SwitchKind {
    /// Exact (`=:=`) comparison of `val` against each key.
    Exact,
    /// `val` is known to be a tuple; compare its arity against each `Small` key.
    TupleArity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SwitchKey {
    Small(i64),
    Atom(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwitchCase {
    pub key: SwitchKey,
    pub target: BlockId,
    pub args: Vec<ValId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    /// `=:=`
    EqExact,
    /// `=/=`
    NeExact,
    /// `==`
    Eq,
    /// `/=`
    Ne,
    /// `<`
    Lt,
    /// `>=`
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeTest {
    Integer,
    Float,
    Number,
    Atom,
    Pid,
    Reference,
    Port,
    Nil,
    Binary,
    Bitstring,
    List,
    NonEmptyList,
    Tuple,
    Map,
    Function,
    Boolean,
    AnyNativeRecord,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Neg,
    /// `[F64]` → F64 square root (`math:sqrt/1` on a value proven to be a float, rewritten by
    /// `opt::unbox`); a negative operand gives NaN, which fails with `badarith` like OTP.
    Sqrt,
}

/// BIFs with an inline machine-code fast path (`PrimOp::Bif`). Every other input takes the
/// generic `beamrt_apply_mfa` slow path, so results and exceptions are exactly the BIF's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlineBif {
    /// `erlang:element/2` `[index, tuple]`.
    Element,
    /// `erlang:tuple_size/1` `[tuple]`.
    TupleSize,
    /// `erlang:hd/1` `[list]`.
    Hd,
    /// `erlang:tl/1` `[list]`.
    Tl,
    /// `erlang:byte_size/1` `[bitstring]`.
    ByteSize,
    /// `erlang:bit_size/1` `[bitstring]`.
    BitSize,
    /// `math:sqrt/1` `[number]` (fast path: boxed float operand, finite result, heap room).
    MathSqrt,
    /// `erlang:trunc/1` `[number]` (fast path: small integer → itself; boxed float with
    /// magnitude below 2^59 → the truncated fixnum; bignums, larger floats and non-numbers
    /// take the BIF itself, so bignum results and `badarg` are exactly OTP's).
    Trunc,
    /// `erlang:'rem'/2` `[dividend, divisor]` (fast path: two small integers, non-zero
    /// divisor: hardware remainder, sign of the dividend like OTP).
    Rem,
    /// `erlang:'div'/2` `[dividend, divisor]` (fast path: two small integers, divisor neither
    /// 0 nor -1: hardware truncating division).
    Div,
    /// `erlang:'band'/2` `[a, b]` (fast path: two small integers; the AND of the two tagged
    /// words is the tagged result).
    Band,
    /// `erlang:'bor'/2` `[a, b]` (fast path: two small integers).
    Bor,
    /// `erlang:'bxor'/2` `[a, b]` (fast path: two small integers).
    Bxor,
    /// `erlang:'bsl'/2` `[int, shift]` (fast path: small `int`, constant small `shift`, result
    /// still a fixnum; a negative constant shifts right).
    Bsl,
    /// `erlang:'bsr'/2` `[int, shift]` (fast path: small `int`, constant small `shift`; a
    /// negative constant shifts left, with the `bsl` fixnum check).
    Bsr,
    /// `erlang:'bnot'/1` `[int]` (fast path: small integer; `bnot X == -X - 1` is always a
    /// fixnum).
    Bnot,
}

/// Unboxed 64-bit signed two's-complement bitwise operation on `I64` values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntBitOp {
    /// `[I64, I64]` → `I64`: `lhs & rhs`.
    Band,
    /// `[I64, I64]` → `I64`: `lhs | rhs`.
    Bor,
    /// `[I64, I64]` → `I64`: `lhs ^ rhs`.
    Bxor,
    /// `[I64]` → `I64`: `!src` (`src ^ -1`).
    Bnot,
    /// `[I64]` → `I64`: `src << amt` (`amt` in `0..=63`, caller guarantees no signed overflow).
    Shl(u8),
    /// `[I64]` → `I64`: arithmetic right shift `src >> amt` (`amt` in `0..=63`).
    Sar(u8),
}

/// Binary segment kind for matching and construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BsKind {
    Integer,
    Float,
    Binary,
    Utf8,
    Utf16,
    Utf32,
    /// Construction only: literal bytes from `BsSegment::bytes`.
    String,
    /// Construction only: `<<Bin/binary, ...>>` append optimisation (first segment).
    Append,
    /// Construction only: private append (first segment).
    PrivateAppend,
}

/// Field flags bit set (same values as BEAM `field_flags`).
pub const BS_FLAG_LITTLE: u32 = 0x02;
pub const BS_FLAG_SIGNED: u32 = 0x04;
pub const BS_FLAG_NATIVE: u32 = 0x10;
/// Not a BEAM flag: the segment's size operand is the literal default size (`{atom,all}`
/// of a whole `binary` segment, `{atom,undefined}` of `utf*` segments), set by the lifter
/// from the operand itself. A run-time size value equal to those atoms is just an invalid
/// size (OTP's loader resolves the literal; a register holding `all` is `badarg`).
pub const BS_FLAG_DEFAULT_SIZE: u32 = 0x100;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BsSegment {
    pub kind: BsKind,
    pub unit: u32,
    pub flags: u32,
    /// Literal bytes for `BsKind::String` segments; empty otherwise.
    pub bytes: Vec<u8>,
}

/// `module`/`name` atoms of a native record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecordName {
    pub mod_atom: u32,
    pub name_atom: u32,
}

/// How an instruction names the native record it expects (OTP 29 local / external forms).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecordRef {
    /// The anonymous `'_'` id: any record.
    Any,
    /// A bare name atom (`#name{}` in the module `mod_atom` defining it): field access matches
    /// by name only; creation takes that module's own declaration.
    Local(RecordName),
    /// `{Module, Name}` (`#m:name{}`): module and name must match and the record be exported.
    External(RecordName),
}

/// Scope of `is_record_accessible`: `external` (exported records only), or the module the
/// instruction is in (exported records and that module's own).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecordScope {
    External,
    Module { mod_atom: u32 },
}

/// Primitive operations carried by `SsaInstr::Prim`. Unless stated otherwise operands and
/// results are `Term`. "→ bool" means one `Bool` result (consumed by a `Branch`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrimOp {
    // ---- Guards / tests (no fail edge) ----
    /// `[v]` → bool.
    TypeTest(TypeTest),
    /// `[v, arity]` → bool (`is_function2`).
    IsFunctionArity,
    /// `[tuple]` → bool: tuple has `arity` elements (operand is known to be a tuple).
    TestArity(u32),
    /// `[v]` → bool: `v` is a tuple of `arity` whose first element is atom `tag_atom`.
    IsTaggedTuple { arity: u32, tag_atom: u32 },
    /// `[v]` → bool: a native record with exactly this module and name.
    IsNativeRecord(RecordName),
    /// `[v]` → bool: a native record accessible from the scope.
    IsRecordAccessible(RecordScope),
    /// `[a, b]` → bool.
    Cmp(CmpOp),
    /// `[map, key1, ...]` → bool: `map` has all keys.
    HasMapFields,
    // ---- Data ----
    /// `[tuple, val]` → tuple' (copy of `tuple` with 0-based element `idx` replaced).
    TupleSetElement { idx: u32 },
    /// `[tuple, val1, ...]` → tuple' (tuple record update, 0-based `idxs`, tuple size `size`).
    /// `inplace` is the compiler's reuse hint only.
    UpdateRecord {
        size: u32,
        idxs: Vec<u32>,
        inplace: bool,
    },
    /// `[map, key1, ...]` → `[val1, ...]`; fails if not a map or any key is missing.
    MapGetElements,
    /// `[map, k1, v1, ...]` → map'; fails (`badmap`) if not a map.
    MapPutAssoc,
    /// `[map, k1, v1, ...]` → map'; fails (`badmap`/`badkey`) on non-map or missing key.
    MapPutExact,
    /// Native record construction/update. `create`: `[v1, ...]`; else `[src, v1, ...]`.
    /// The update form ignores `record` (OTP `put_record` with a source). → record; may fail.
    PutRecord {
        record: RecordRef,
        create: bool,
        keys: Vec<u32>,
    },
    /// `[rec]` → `[v1, ...]` for `keys`; fails if not an accessible record with those keys.
    GetRecordElements { keys: Vec<u32> },
    /// `[rec]` → value of `field`; fails on non-record / missing field.
    GetRecordField {
        record: RecordRef,
        field: u32,
    },
    // ---- Exceptions ----
    /// `[]` → `[class, reason, raw_stacktrace]` (first instruction of a `try` handler path).
    GetException,
    /// `[]` → `[value]`: `catch` result of the pending exception (`Reason` for throw,
    /// `{'EXIT', {Reason, Stack}}` for error, `{'EXIT', Reason}` for exit).
    CatchValue,
    /// `[raw_stacktrace]` → stacktrace term.
    BuildStacktrace,
    /// `[class, reason, raw_stacktrace]` → `[badarg]` (`raw_raise`): raises if `class` is a
    /// valid class, otherwise continues with the atom `badarg`.
    RawRaise,
    /// `[raw_stacktrace, value]` → never returns (`raise/2` re-raise).
    ReRaise,
    /// `[reason]` → never returns: raise `reason` with constant `class` (`abi::EXC_*`);
    /// used instead of `SsaTerm::Raise` when the exception must go to a local handler.
    Raise { class: u64 },
    // ---- Floats ----
    /// `[term]` → F64; fails (`badarith`) if not a number.
    FloatFromTerm,
    /// `[term]` → F64 (operand is known to be a boxed float).
    FloatUnbox,
    /// `[F64]` → Term (boxed float).
    FloatBox,
    /// `[F64, F64]` (or `[F64]` for `Neg`) → F64; fails (`badarith`) on non-finite result.
    FloatArith(FloatOp),
    /// `FloatArith(Add | Sub | Mul | Div | Sqrt)` without its finiteness check: pure, never
    /// fails. Only created by `lower_rt` (never by the optimizer) for a result that a later
    /// checked `FloatArith` of the same block -- same exception edge, no `Line` in between,
    /// only pure / `badarith`-raising float instructions in between -- reads as an operand
    /// through which IEEE-754 propagates non-finiteness (`Add`/`Sub`/`Mul` operands, `Div`
    /// dividend, `Sqrt` operand), so the identical `error:badarith` (same line, same
    /// handler) is raised there instead (`lower_rt::elide_float_checks`).
    FloatArithUnchecked(FloatOp),
    /// `[F64, F64]` → Bool/Term: `lhs < rhs` (`Lt`) or `lhs >= rhs` (`Ge`) on two unboxed
    /// floats (`opt::unbox` rewrites a `Cmp(Lt | Ge)` of two certain floats). Erlang floats
    /// are never NaN, so the IEEE order is the term order (`-0.0 < 0.0` is false in both).
    /// Pure, never fails; no other `CmpOp`.
    FloatCmp(CmpOp),
    /// `[F64]` → Term: `erlang:trunc/1` of an unboxed (finite) float (`opt::unbox` rewrites a
    /// `Bif { Trunc }` of a certain float). Never fails: a small integer inline
    /// (`cvttsd2si` / `fcvtzs` + a fixnum range check), a bignum (`|x| >= 2^59`) on a cold
    /// path that boxes the float and calls `mod_atom:fun_atom/1` (`erlang:trunc/1`).
    FloatTrunc { mod_atom: u32, fun_atom: u32 },
    /// Unboxed 64-bit signed two's-complement bitwise operation (`[I64, I64]` or `[I64]` →
    /// `I64`). Pure, never fails (`fail` must be `None`).
    IntBitOp(IntBitOp),
    // ---- Inline BIFs ----
    /// `CallBif mod_atom:fun_atom(args)` of an `InlineBif` (rewritten by `opt::fold`): `[args]`
    /// → Term. Inline fast path; any other input calls the BIF itself (`beamrt_apply_mfa`) on
    /// a cold path, whose exception goes to `fail` (the `CallBif`'s `exc`) or propagates.
    Bif {
        bif: InlineBif,
        mod_atom: u32,
        fun_atom: u32,
    },
    // ---- Receive ----
    /// `[timeout]`: fails with `error:timeout_value` unless `timeout` is `infinity` or an
    /// integer in `0..=16#FFFFFFFF`; emitted right before `RecvWait { timeout: Some(_) }`.
    CheckTimeout,
    /// Advance the save pointer to the next message (`loop_rec_end`).
    RecvNext,
    /// Receive timed out: reset the save pointer (`timeout`).
    RecvTimeout,
    /// `[]` → `[marker]`.
    RecvMarkerReserve,
    /// `[marker, ref]`.
    RecvMarkerBind,
    /// `[ref]`.
    RecvMarkerUse,
    /// `[ref]`.
    RecvMarkerClear,
    // ---- Binary matching (match context values are `Term`) ----
    /// `[bin]` → `[ctx]`; fails if not a bitstring. A match context operand is accepted
    /// (resumed) as-is.
    BsStartMatch,
    /// `[ctx]` → `[pos]`.
    BsGetPosition,
    /// `[ctx, pos]`.
    BsSetPosition,
    /// `[ctx]` → `[rest_bitstring]`.
    BsGetTail,
    /// `[ctx]` → bool: exactly `bits` bits remain.
    BsTestTail { bits: u64 },
    /// `[ctx]` → bool: remaining bit count is a multiple of `unit`.
    BsTestUnit { unit: u32 },
    /// `[ctx]` → bool: at least `bits` bits remain and the remainder is a multiple of `unit`.
    BsEnsureAtLeast { bits: u64, unit: u32 },
    /// `[ctx]` → bool: exactly `bits` bits remain.
    BsEnsureExactly { bits: u64 },
    /// `[ctx]` → bool: the next `bits` bits equal `bytes`; advances the position on success.
    BsMatchString { bits: u64, bytes: Vec<u8> },
    /// `[ctx]` → bool: the next `bits` (<= 64) bits equal `value`; advances on success.
    BsEqual { bits: u32, value: u64 },
    /// `[ctx, size]` (`Integer`/`Float`/`Binary`; `size` is a small or the atom `all`) or
    /// `[ctx]` (`Utf8/16/32`) → `[value]`; advances; fails if the segment does not match.
    BsGet { kind: BsKind, unit: u32, flags: u32 },
    /// Same operands as `BsGet`, no result.
    BsSkip { kind: BsKind, unit: u32, flags: u32 },
    /// `[size]` → `[writable_binary]` (`bs_init_writable`).
    BsInitWritable,
    /// Binary construction. Operands: for each non-`String` segment, `[value, size]` in order
    /// (`size` is a small, or the atom `all`/`undefined`). → `[bitstring]`; may fail.
    BsCreateBin { unit: u32, segments: Vec<BsSegment> },
    // ---- Misc ----
    /// Marks a NIF stub function (`-nifs`). `[mod, fun, arity]` → bool: a NIF is loaded for
    /// `mod:fun/arity` (the lifter then tail-calls `mod:fun(Args)` through the dynamic
    /// resolver, else falls through into the Erlang body). `[]` → no result (legacy marker).
    NifStart,
}

macro_rules! define_enum_codes {
    ($ty:ident, $to_fn:ident, $from_fn:ident, { $($variant:ident => $code:literal),+ $(,)? }) => {
        pub const fn $to_fn(v: $ty) -> u32 {
            match v {
                $($ty::$variant => $code,)+
            }
        }

        pub const fn $from_fn(code: u32) -> Option<$ty> {
            match code {
                $($code => Some($ty::$variant),)+
                _ => None,
            }
        }
    };
    ($ty:ident, $to_fn:ident, $from_fn:ident, consts { $($cname:ident: $variant:ident => $code:literal),+ $(,)? }) => {
        $(pub const $cname: u32 = $code;)+

        pub const fn $to_fn(v: $ty) -> u32 {
            match v {
                $($ty::$variant => $cname,)+
            }
        }

        pub const fn $from_fn(code: u32) -> Option<$ty> {
            match code {
                $($cname => Some($ty::$variant),)+
                _ => None,
            }
        }
    };
}

// Canonical wire codes (`0..=16`) for `TypeTest`.
define_enum_codes!(TypeTest, type_test_code, type_test_from_code, {
    Integer => 0,
    Float => 1,
    Number => 2,
    Atom => 3,
    Pid => 4,
    Reference => 5,
    Port => 6,
    Nil => 7,
    Binary => 8,
    Bitstring => 9,
    List => 10,
    NonEmptyList => 11,
    Tuple => 12,
    Map => 13,
    Function => 14,
    Boolean => 15,
    AnyNativeRecord => 16,
});

// Canonical wire codes (`0..=8`) for `BsKind`.
define_enum_codes!(BsKind, bs_kind_code, bs_kind_from_code, consts {
    BSK_INTEGER: Integer => 0,
    BSK_FLOAT: Float => 1,
    BSK_BINARY: Binary => 2,
    BSK_UTF8: Utf8 => 3,
    BSK_UTF16: Utf16 => 4,
    BSK_UTF32: Utf32 => 5,
    BSK_STRING: String => 6,
    BSK_APPEND: Append => 7,
    BSK_PRIVATE_APPEND: PrivateAppend => 8,
});

// Canonical wire codes (`0..=5`) for `CmpOp`.
define_enum_codes!(CmpOp, cmp_op_code, cmp_op_from_code, {
    EqExact => 0,
    NeExact => 1,
    Eq => 2,
    Ne => 3,
    Lt => 4,
    Ge => 5,
});

// Canonical wire codes (`0..=5`) for `FloatOp`.
// `Sqrt` is core-only (never emitted to the runtime primitive table).
define_enum_codes!(FloatOp, float_op_code, float_op_from_code, {
    Add => 0,
    Sub => 1,
    Mul => 2,
    Div => 3,
    Neg => 4,
    Sqrt => 5,
});

// Canonical wire codes (`0..=15`) for `InlineBif`.
define_enum_codes!(InlineBif, inline_bif_code, inline_bif_from_code, {
    Element => 0,
    TupleSize => 1,
    Hd => 2,
    Tl => 3,
    ByteSize => 4,
    BitSize => 5,
    MathSqrt => 6,
    Trunc => 7,
    Rem => 8,
    Div => 9,
    Band => 10,
    Bor => 11,
    Bxor => 12,
    Bsl => 13,
    Bsr => 14,
    Bnot => 15,
});

/// Stable primitive descriptor opcodes (fixed values; never renumber by declaration order).
pub const PRIM_TYPE_TEST: u32 = 1;
pub const PRIM_IS_FUNCTION_ARITY: u32 = 2;
pub const PRIM_TEST_ARITY: u32 = 3;
pub const PRIM_IS_TAGGED_TUPLE: u32 = 4;
pub const PRIM_IS_NATIVE_RECORD: u32 = 5;
pub const PRIM_IS_RECORD_ACCESSIBLE: u32 = 6;
pub const PRIM_CMP: u32 = 7;
pub const PRIM_HAS_MAP_FIELDS: u32 = 8;
pub const PRIM_TUPLE_SET_ELEMENT: u32 = 9;
pub const PRIM_UPDATE_RECORD: u32 = 10;
pub const PRIM_MAP_GET_ELEMENTS: u32 = 11;
pub const PRIM_MAP_PUT_ASSOC: u32 = 12;
pub const PRIM_MAP_PUT_EXACT: u32 = 13;
pub const PRIM_PUT_RECORD: u32 = 14;
pub const PRIM_GET_RECORD_ELEMENTS: u32 = 15;
pub const PRIM_GET_RECORD_FIELD: u32 = 16;
// 17 is intentionally unused (historical gap; preserved for ABI stability).
pub const PRIM_GET_EXCEPTION: u32 = 18;
pub const PRIM_CATCH_VALUE: u32 = 19;
pub const PRIM_BUILD_STACKTRACE: u32 = 20;
pub const PRIM_RAW_RAISE: u32 = 21;
pub const PRIM_RE_RAISE: u32 = 22;
pub const PRIM_RAISE: u32 = 23;
pub const PRIM_FLOAT_FROM_TERM: u32 = 24;
pub const PRIM_FLOAT_UNBOX: u32 = 25;
pub const PRIM_FLOAT_BOX: u32 = 26;
pub const PRIM_FLOAT_ARITH: u32 = 27;
pub const PRIM_CHECK_TIMEOUT: u32 = 28;
pub const PRIM_RECV_NEXT: u32 = 29;
pub const PRIM_RECV_TIMEOUT: u32 = 30;
pub const PRIM_RECV_MARKER_RESERVE: u32 = 31;
pub const PRIM_RECV_MARKER_BIND: u32 = 32;
pub const PRIM_RECV_MARKER_USE: u32 = 33;
pub const PRIM_RECV_MARKER_CLEAR: u32 = 34;
pub const PRIM_BS_START_MATCH: u32 = 35;
pub const PRIM_BS_GET_POSITION: u32 = 36;
pub const PRIM_BS_SET_POSITION: u32 = 37;
pub const PRIM_BS_GET_TAIL: u32 = 38;
pub const PRIM_BS_TEST_TAIL: u32 = 39;
pub const PRIM_BS_TEST_UNIT: u32 = 40;
pub const PRIM_BS_ENSURE_AT_LEAST: u32 = 41;
pub const PRIM_BS_ENSURE_EXACTLY: u32 = 42;
pub const PRIM_BS_MATCH_STRING: u32 = 43;
pub const PRIM_BS_EQUAL: u32 = 44;
pub const PRIM_BS_GET: u32 = 45;
pub const PRIM_BS_SKIP: u32 = 46;
pub const PRIM_BS_INIT_WRITABLE: u32 = 47;
pub const PRIM_BS_CREATE_BIN: u32 = 48;
pub const PRIM_NIF_START: u32 = 49;

/// Descriptor opcode of primitives that only exist inside `beamc-core` (no `beamrt` handler).
pub const PRIM_OP_CORE_ONLY: u32 = 0xFFFF_FFFF;

/// Canonical primitive descriptor opcode for `op` (`PRIM_OP_CORE_ONLY` for core-only variants).
pub fn prim_opcode(op: &PrimOp) -> u32 {
    match op {
        PrimOp::TypeTest(_) => PRIM_TYPE_TEST,
        PrimOp::IsFunctionArity => PRIM_IS_FUNCTION_ARITY,
        PrimOp::TestArity(_) => PRIM_TEST_ARITY,
        PrimOp::IsTaggedTuple { .. } => PRIM_IS_TAGGED_TUPLE,
        PrimOp::IsNativeRecord(_) => PRIM_IS_NATIVE_RECORD,
        PrimOp::IsRecordAccessible(_) => PRIM_IS_RECORD_ACCESSIBLE,
        PrimOp::Cmp(_) => PRIM_CMP,
        PrimOp::HasMapFields => PRIM_HAS_MAP_FIELDS,
        PrimOp::TupleSetElement { .. } => PRIM_TUPLE_SET_ELEMENT,
        PrimOp::UpdateRecord { .. } => PRIM_UPDATE_RECORD,
        PrimOp::MapGetElements => PRIM_MAP_GET_ELEMENTS,
        PrimOp::MapPutAssoc => PRIM_MAP_PUT_ASSOC,
        PrimOp::MapPutExact => PRIM_MAP_PUT_EXACT,
        PrimOp::PutRecord { .. } => PRIM_PUT_RECORD,
        PrimOp::GetRecordElements { .. } => PRIM_GET_RECORD_ELEMENTS,
        PrimOp::GetRecordField { .. } => PRIM_GET_RECORD_FIELD,
        PrimOp::GetException => PRIM_GET_EXCEPTION,
        PrimOp::CatchValue => PRIM_CATCH_VALUE,
        PrimOp::BuildStacktrace => PRIM_BUILD_STACKTRACE,
        PrimOp::RawRaise => PRIM_RAW_RAISE,
        PrimOp::ReRaise => PRIM_RE_RAISE,
        PrimOp::Raise { .. } => PRIM_RAISE,
        PrimOp::FloatFromTerm => PRIM_FLOAT_FROM_TERM,
        PrimOp::FloatUnbox => PRIM_FLOAT_UNBOX,
        PrimOp::FloatBox => PRIM_FLOAT_BOX,
        PrimOp::FloatArith(FloatOp::Sqrt)
        | PrimOp::FloatArithUnchecked(_)
        | PrimOp::Bif { .. }
        | PrimOp::FloatCmp(_)
        | PrimOp::FloatTrunc { .. }
        | PrimOp::IntBitOp(_) => PRIM_OP_CORE_ONLY,
        PrimOp::FloatArith(_) => PRIM_FLOAT_ARITH,
        PrimOp::CheckTimeout => PRIM_CHECK_TIMEOUT,
        PrimOp::RecvNext => PRIM_RECV_NEXT,
        PrimOp::RecvTimeout => PRIM_RECV_TIMEOUT,
        PrimOp::RecvMarkerReserve => PRIM_RECV_MARKER_RESERVE,
        PrimOp::RecvMarkerBind => PRIM_RECV_MARKER_BIND,
        PrimOp::RecvMarkerUse => PRIM_RECV_MARKER_USE,
        PrimOp::RecvMarkerClear => PRIM_RECV_MARKER_CLEAR,
        PrimOp::BsStartMatch => PRIM_BS_START_MATCH,
        PrimOp::BsGetPosition => PRIM_BS_GET_POSITION,
        PrimOp::BsSetPosition => PRIM_BS_SET_POSITION,
        PrimOp::BsGetTail => PRIM_BS_GET_TAIL,
        PrimOp::BsTestTail { .. } => PRIM_BS_TEST_TAIL,
        PrimOp::BsTestUnit { .. } => PRIM_BS_TEST_UNIT,
        PrimOp::BsEnsureAtLeast { .. } => PRIM_BS_ENSURE_AT_LEAST,
        PrimOp::BsEnsureExactly { .. } => PRIM_BS_ENSURE_EXACTLY,
        PrimOp::BsMatchString { .. } => PRIM_BS_MATCH_STRING,
        PrimOp::BsEqual { .. } => PRIM_BS_EQUAL,
        PrimOp::BsGet { .. } => PRIM_BS_GET,
        PrimOp::BsSkip { .. } => PRIM_BS_SKIP,
        PrimOp::BsInitWritable => PRIM_BS_INIT_WRITABLE,
        PrimOp::BsCreateBin { .. } => PRIM_BS_CREATE_BIN,
        PrimOp::NifStart => PRIM_NIF_START,
    }
}

/// Whether the runtime may run a GC before executing primitive opcode `op` (shared by
/// `lower_rt::instr_may_collect` and `beamrt::prim::may_create_offheap_binary`).
pub const fn prim_opcode_may_collect(op: u32) -> bool {
    op == PRIM_BS_CREATE_BIN || op == PRIM_GET_EXCEPTION
}

/// Whether the runtime may run a GC before executing primitive `op`.
pub fn prim_may_collect(op: &PrimOp) -> bool {
    prim_opcode_may_collect(prim_opcode(op))
}

/// Lift decoded OTP 29 `BeamProgram` into `SsaProgram`.
///
/// The program is closed-world: remote calls are resolved to `FuncId`s when the callee module
/// is part of `prog`, to `CallBif` when the MFA is an OTP 29 BIF, and to `CallApply` (runtime
/// `error_handler:undefined_function/3` path) otherwise. Every lifted function is checked by
/// `verify_function` before it is returned.
pub fn lift_program(prog: &BeamProgram) -> Result<SsaProgram, CompileError> {
    program::lift_program(prog)
}

/// `lift_program` in build mode `mode` (`program::lift_program_mode`).
pub fn lift_program_mode(prog: &BeamProgram, mode: u64) -> Result<SsaProgram, CompileError> {
    program::lift_program_mode(prog, mode)
}

/// Single-source match over instruction definitions (`single`, `pair`, `slice`, `none`).
/// Instantiated both for `Vec<ValId>` collection and allocation-free membership queries,
/// preserving per-slice Aeneas extraction names and loop structures.
macro_rules! ssa_match_instr_defs {
    (
        $ins:expr,
        single($single_dst:ident) => $on_single:expr,
        pair($pair_dst:ident, $pair_has_msg:ident) => $on_pair:expr,
        slice($slice_dsts:ident) => $on_slice:expr,
        none => $on_none:expr $(,)?
    ) => {
        match $ins {
            $crate::ssa::SsaInstr::ConstSmall { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::ConstAtom { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::ConstNil { dst: $single_dst }
            | $crate::ssa::SsaInstr::ConstFloatBits { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::ConstLiteral { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::BoxI64 { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::UnboxI64 { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::Add { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::Sub { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::Mul { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::IntDiv { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::IntRem { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::CmpEq { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::CmpLt { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::MakeTuple { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::TupleGet { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::MakeCons { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::ConsHead { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::ConsTail { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::CallBif { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::CallApply { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::MakeFun { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::CallFun { dst: $single_dst, .. }
            | $crate::ssa::SsaInstr::Send { dst: $single_dst, .. } => $on_single,
            $crate::ssa::SsaInstr::RecvPeek {
                dst: $pair_dst,
                has_msg: $pair_has_msg,
            } => $on_pair,
            $crate::ssa::SsaInstr::CallDirect { dsts: $slice_dsts, .. }
            | $crate::ssa::SsaInstr::Prim { dsts: $slice_dsts, .. } => $on_slice,
            $crate::ssa::SsaInstr::RecvWait { .. }
            | $crate::ssa::SsaInstr::RecvRemove
            | $crate::ssa::SsaInstr::RedsCheck { .. }
            | $crate::ssa::SsaInstr::HeapCheck { .. }
            | $crate::ssa::SsaInstr::Line { .. } => $on_none,
        }
    };
}
pub(crate) use ssa_match_instr_defs;

macro_rules! ssa_instr_defs_body {
    ($ins:expr, $out:expr, $push_slice:ident) => {
        $crate::ssa::ssa_match_instr_defs!(
            $ins,
            single(dst) => $out.push(*dst),
            pair(dst, has_msg) => {
                $out.push(*dst);
                $out.push(*has_msg);
            },
            slice(dsts) => $push_slice($out, dsts),
            none => {},
        )
    };
}
pub(crate) use ssa_instr_defs_body;

macro_rules! ssa_instr_uses_body {
    ($ins:expr, $out:expr, $push_slice:ident) => {
        match $ins {
            $crate::ssa::SsaInstr::ConstSmall { .. }
            | $crate::ssa::SsaInstr::ConstAtom { .. }
            | $crate::ssa::SsaInstr::ConstNil { .. }
            | $crate::ssa::SsaInstr::ConstFloatBits { .. }
            | $crate::ssa::SsaInstr::ConstLiteral { .. }
            | $crate::ssa::SsaInstr::RecvPeek { .. }
            | $crate::ssa::SsaInstr::RecvRemove
            | $crate::ssa::SsaInstr::RedsCheck { .. }
            | $crate::ssa::SsaInstr::HeapCheck { .. }
            | $crate::ssa::SsaInstr::Line { .. } => {}
            $crate::ssa::SsaInstr::BoxI64 { src, .. }
            | $crate::ssa::SsaInstr::UnboxI64 { src, .. } => $out.push(*src),
            $crate::ssa::SsaInstr::Add { lhs, rhs, .. }
            | $crate::ssa::SsaInstr::Sub { lhs, rhs, .. }
            | $crate::ssa::SsaInstr::Mul { lhs, rhs, .. }
            | $crate::ssa::SsaInstr::IntDiv { lhs, rhs, .. }
            | $crate::ssa::SsaInstr::IntRem { lhs, rhs, .. }
            | $crate::ssa::SsaInstr::CmpEq { lhs, rhs, .. }
            | $crate::ssa::SsaInstr::CmpLt { lhs, rhs, .. } => {
                $out.push(*lhs);
                $out.push(*rhs);
            }
            $crate::ssa::SsaInstr::MakeTuple { elems, .. } => $push_slice($out, elems),
            $crate::ssa::SsaInstr::TupleGet { tuple, .. } => $out.push(*tuple),
            $crate::ssa::SsaInstr::MakeCons { head, tail, .. } => {
                $out.push(*head);
                $out.push(*tail);
            }
            $crate::ssa::SsaInstr::ConsHead { list, .. }
            | $crate::ssa::SsaInstr::ConsTail { list, .. } => $out.push(*list),
            $crate::ssa::SsaInstr::CallDirect { args, .. }
            | $crate::ssa::SsaInstr::CallBif { args, .. }
            | $crate::ssa::SsaInstr::Prim { args, .. } => $push_slice($out, args),
            $crate::ssa::SsaInstr::MakeFun { free, .. } => $push_slice($out, free),
            $crate::ssa::SsaInstr::CallFun { fun_val, args, .. } => {
                $out.push(*fun_val);
                $push_slice($out, args);
            }
            $crate::ssa::SsaInstr::CallApply {
                mod_val,
                fun_val,
                args,
                ..
            } => {
                $out.push(*mod_val);
                $out.push(*fun_val);
                $push_slice($out, args);
            }
            $crate::ssa::SsaInstr::Send { pid, msg, .. } => {
                $out.push(*pid);
                $out.push(*msg);
            }
            $crate::ssa::SsaInstr::RecvWait { timeout, .. } => {
                if let Some(t) = timeout {
                    $out.push(*t);
                }
            }
        }
    };
}
pub(crate) use ssa_instr_uses_body;

macro_rules! ssa_instr_side_exit_body {
    ($ins:expr) => {
        match $ins {
            $crate::ssa::SsaInstr::UnboxI64 { fail, .. }
            | $crate::ssa::SsaInstr::IntDiv { fail, .. }
            | $crate::ssa::SsaInstr::IntRem { fail, .. } => Some(*fail),
            $crate::ssa::SsaInstr::Add { overflow, .. }
            | $crate::ssa::SsaInstr::Sub { overflow, .. }
            | $crate::ssa::SsaInstr::Mul { overflow, .. } => *overflow,
            $crate::ssa::SsaInstr::CallDirect { exc, .. }
            | $crate::ssa::SsaInstr::CallBif { exc, .. }
            | $crate::ssa::SsaInstr::CallApply { exc, .. }
            | $crate::ssa::SsaInstr::CallFun { exc, .. } => *exc,
            $crate::ssa::SsaInstr::Prim { fail, .. } => *fail,
            $crate::ssa::SsaInstr::RecvWait { timeout_bb, .. } => *timeout_bb,
            _ => None,
        }
    };
}
pub(crate) use ssa_instr_side_exit_body;

macro_rules! ssa_term_uses_body {
    ($t:expr, $out:expr, $push_slice:ident) => {
        match $t {
            $crate::ssa::SsaTerm::Return(v) => $push_slice($out, v),
            $crate::ssa::SsaTerm::Jump { args, .. } => $push_slice($out, args),
            $crate::ssa::SsaTerm::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                $out.push(*cond);
                $push_slice($out, then_args);
                $push_slice($out, else_args);
            }
            $crate::ssa::SsaTerm::Switch {
                val,
                cases,
                default_args,
                ..
            } => {
                $out.push(*val);
                let mut k = 0;
                while k < cases.len() {
                    $push_slice($out, &cases[k].args);
                    k += 1;
                }
                $push_slice($out, default_args);
            }
            $crate::ssa::SsaTerm::TailCallDirect { args, .. }
            | $crate::ssa::SsaTerm::TailCallBif { args, .. } => $push_slice($out, args),
            $crate::ssa::SsaTerm::TailCallApply {
                mod_val,
                fun_val,
                args,
            } => {
                $out.push(*mod_val);
                $out.push(*fun_val);
                $push_slice($out, args);
            }
            $crate::ssa::SsaTerm::TailCallFun { fun_val, args } => {
                $out.push(*fun_val);
                $push_slice($out, args);
            }
            $crate::ssa::SsaTerm::Raise { reason, .. } => $out.push(*reason),
            $crate::ssa::SsaTerm::Unreachable => {}
        }
    };
}
pub(crate) use ssa_term_uses_body;

/// Canonical terminator arm indices: 0 = Jump, 1 = then, 2 = else, 3 = Switch default,
/// 4 + k = Switch case k.
pub(crate) const TERM_ARM_JUMP: u32 = 0;
pub(crate) const TERM_ARM_THEN: u32 = 1;
pub(crate) const TERM_ARM_ELSE: u32 = 2;
pub(crate) const TERM_ARM_DEFAULT: u32 = 3;
pub(crate) const TERM_ARM_CASE0: u32 = 4;

/// Single-source match over terminator normal-control successors yielding `(target, args, arm)`.
/// Order matches `opt::ir::term_arms` and `opt::cfg::push_term_succs`: Jump target; Branch then,
/// else; Switch cases `0..cases.len()`, default. Callers consume whichever fields they need with
/// zero intermediate allocation.
macro_rules! ssa_match_term_succs {
    ($t:expr, |$target:ident, $args:ident $(, $arm:ident)?| $emit:expr) => {
        match $t {
            $crate::ssa::SsaTerm::Jump { target, args } => {
                let $target = *target;
                let $args = args;
                $(let $arm: u32 = $crate::ssa::TERM_ARM_JUMP;)?
                $emit;
            }
            $crate::ssa::SsaTerm::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                {
                    let $target = *then_bb;
                    let $args = then_args;
                    $(let $arm: u32 = $crate::ssa::TERM_ARM_THEN;)?
                    $emit;
                }
                {
                    let $target = *else_bb;
                    let $args = else_args;
                    $(let $arm: u32 = $crate::ssa::TERM_ARM_ELSE;)?
                    $emit;
                }
            }
            $crate::ssa::SsaTerm::Switch {
                cases,
                default,
                default_args,
                ..
            } => {
                let mut k = 0;
                while k < cases.len() {
                    let $target = cases[k].target;
                    let $args = &cases[k].args;
                    $(let $arm: u32 = $crate::ssa::TERM_ARM_CASE0 + k as u32;)?
                    $emit;
                    k += 1;
                }
                {
                    let $target = *default;
                    let $args = default_args;
                    $(let $arm: u32 = $crate::ssa::TERM_ARM_DEFAULT;)?
                    $emit;
                }
            }
            $crate::ssa::SsaTerm::Return(_)
            | $crate::ssa::SsaTerm::TailCallDirect { .. }
            | $crate::ssa::SsaTerm::Raise { .. }
            | $crate::ssa::SsaTerm::Unreachable
            | $crate::ssa::SsaTerm::TailCallApply { .. }
            | $crate::ssa::SsaTerm::TailCallFun { .. }
            | $crate::ssa::SsaTerm::TailCallBif { .. } => {}
        }
    };
}
pub(crate) use ssa_match_term_succs;

fn val_in_slice(vs: &[ValId], v: ValId) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < vs.len() {
        if vs[k] == v {
            found = true;
        }
        k += 1;
    }
    found
}

/// Whether `ins` defines value `v` (allocation-free, sharing the canonical defs match).
pub(crate) fn instr_defines(ins: &SsaInstr, v: ValId) -> bool {
    ssa_match_instr_defs!(
        ins,
        single(dst) => *dst == v,
        pair(dst, has_msg) => *dst == v || *has_msg == v,
        slice(dsts) => val_in_slice(dsts, v),
        none => false,
    )
}

/// Entry-structure check outcomes shared across CoreSSA verifier, optimizer WF checker,
/// and lowering shape checker (`u8` codes avoid cross-slice enum collisions in Aeneas).
pub(crate) const ENTRY_OK: u8 = 0;
pub(crate) const ENTRY_NO_BLOCKS: u8 = 1;
pub(crate) const ENTRY_PARAM_ARITY: u8 = 2;
pub(crate) const ENTRY_PARAM_RANGE: u8 = 3;
pub(crate) const ENTRY_PARAM_TYPE: u8 = 4;

/// Single-block id/index consistency predicate.
macro_rules! ssa_block_id_matches_index_body {
    ($blk:expr, $index:expr) => {
        $blk.id.0 as usize == $index
    };
}
pub(crate) use ssa_block_id_matches_index_body;

/// Shared entry-header check: non-empty blocks and entry parameter count matches `param_types`.
macro_rules! ssa_check_entry_header_body {
    ($f:expr) => {{
        if $f.blocks.is_empty() {
            $crate::ssa::ENTRY_NO_BLOCKS
        } else if $f.blocks[0].params.len() != $f.param_types.len() {
            $crate::ssa::ENTRY_PARAM_ARITY
        } else {
            $crate::ssa::ENTRY_OK
        }
    }};
}
pub(crate) use ssa_check_entry_header_body;

/// Shared entry-parameter range and type check (caller supplies type equality predicate).
macro_rules! ssa_check_entry_param_types_body {
    ($f:expr, $type_ok:expr) => {{
        let mut res = $crate::ssa::ENTRY_OK;
        let mut k = 0;
        while k < $f.blocks[0].params.len() {
            if res == $crate::ssa::ENTRY_OK {
                let param = $f.blocks[0].params[k];
                let v = param.0 as usize;
                if v >= $f.val_types.len() {
                    res = $crate::ssa::ENTRY_PARAM_RANGE;
                } else if !$type_ok($f, param, $f.param_types[k]) {
                    res = $crate::ssa::ENTRY_PARAM_TYPE;
                }
            }
            k += 1;
        }
        res
    }};
}
pub(crate) use ssa_check_entry_param_types_body;

/// Structural equality on `ValType` without trait dispatch (Aeneas-friendly).
pub(crate) fn same_val_type(a: ValType, b: ValType) -> bool {
    matches!(
        (a, b),
        (ValType::Term, ValType::Term)
            | (ValType::I64, ValType::I64)
            | (ValType::F64, ValType::F64)
            | (ValType::Bool, ValType::Bool)
            | (ValType::RawHeapPtr, ValType::RawHeapPtr)
    )
}

/// Whether `block.id` matches its block index `index`.
pub(crate) fn block_id_matches_index(block: &SsaBlock, index: usize) -> bool {
    ssa_block_id_matches_index_body!(block, index)
}

/// Whether every block's `id` matches its index in `f.blocks`.
pub(crate) fn has_dense_block_ids(f: &SsaFunction) -> bool {
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        if !block_id_matches_index(&f.blocks[b], b) {
            ok = false;
        }
        b += 1;
    }
    ok
}

fn entry_param_type_ok(f: &SsaFunction, v: ValId, want: ValType) -> bool {
    same_val_type(f.val_types[v.0 as usize], want)
}

fn check_entry_param_types(f: &SsaFunction) -> u8 {
    ssa_check_entry_param_types_body!(f, entry_param_type_ok)
}

/// Shared basic entry-block check: non-empty blocks, entry parameter count matches
/// `param_types`, and every entry parameter is in `val_types` with the declared type.
pub(crate) fn check_entry_structure(f: &SsaFunction) -> u8 {
    let header = ssa_check_entry_header_body!(f);
    if header != ENTRY_OK {
        return header;
    }
    check_entry_param_types(f)
}

/// Direct call (`CallDirect`) and closure-target (`MakeFun`) references of one instruction,
/// returned as `(direct_callee, make_fun_target)`.
/// Matches `SsaInstr` exhaustively so any new variant carrying a `FuncId` must be classified.
pub(crate) fn instr_func_refs(ins: &SsaInstr) -> (Option<u32>, Option<u32>) {
    match ins {
        SsaInstr::CallDirect { callee, .. } => (Some(callee.0), None),
        SsaInstr::MakeFun { callee, .. } => (None, Some(callee.0)),
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::UnboxI64 { .. }
        | SsaInstr::Add { .. }
        | SsaInstr::Sub { .. }
        | SsaInstr::Mul { .. }
        | SsaInstr::IntDiv { .. }
        | SsaInstr::IntRem { .. }
        | SsaInstr::CmpEq { .. }
        | SsaInstr::CmpLt { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::TupleGet { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::Prim { .. } => (None, None),
    }
}

/// Direct tail-call target of a terminator, if any.
/// Matches `SsaTerm` exhaustively so any new variant carrying a `FuncId` must be classified.
pub(crate) fn term_direct_callee(t: &SsaTerm) -> Option<u32> {
    match t {
        SsaTerm::TailCallDirect { callee, .. } => Some(callee.0),
        SsaTerm::Return(_)
        | SsaTerm::Jump { .. }
        | SsaTerm::Branch { .. }
        | SsaTerm::Raise { .. }
        | SsaTerm::Unreachable
        | SsaTerm::Switch { .. }
        | SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => None,
    }
}

fn push_if_some(target: Option<u32>, out: &mut Vec<u32>) {
    if let Some(id) = target {
        out.push(id);
    }
}

fn append_block_func_refs(
    blk: &SsaBlock,
    callees: &mut Vec<u32>,
    make_funs: &mut Vec<u32>,
) {
    let mut i = 0;
    while i < blk.instrs.len() {
        let (direct, made) = instr_func_refs(&blk.instrs[i]);
        push_if_some(direct, callees);
        push_if_some(made, make_funs);
        i += 1;
    }
    push_if_some(term_direct_callee(&blk.term), callees);
}

/// Direct call targets (`CallDirect` / `TailCallDirect`) and `MakeFun` targets of one function,
/// in block and instruction order (preserving duplicates and out-of-range ids).
pub(crate) fn function_func_refs(
    f: &SsaFunction,
    callees: &mut Vec<u32>,
    make_funs: &mut Vec<u32>,
) {
    let mut b = 0;
    while b < f.blocks.len() {
        append_block_func_refs(&f.blocks[b], callees, make_funs);
        b += 1;
    }
}

#[cfg(test)]
mod ssa_internal_tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn instr_defines_matches_instr_defs_on_all_kinds() {
        let samples = [
            SsaInstr::ConstSmall { dst: ValId(1), val: 7 },
            SsaInstr::RecvPeek { dst: ValId(2), has_msg: ValId(3) },
            SsaInstr::CallDirect {
                dsts: vec![ValId(4), ValId(5)],
                callee: FuncId(0),
                args: vec![],
                exc: None,
            },
            SsaInstr::Prim {
                dsts: vec![ValId(6)],
                op: PrimOp::FloatBox,
                args: vec![ValId(1)],
                fail: None,
            },
            SsaInstr::RedsCheck { cost: 1 },
            SsaInstr::RecvRemove,
        ];
        for ins in &samples {
            let mut defs = Vec::new();
            verify::instr_defs(ins, &mut defs);
            for &v in &defs {
                assert!(instr_defines(ins, v), "missing {v:?} on {ins:?}");
            }
            assert!(!instr_defines(ins, ValId(999)), "false positive on {ins:?}");
        }
    }
}
