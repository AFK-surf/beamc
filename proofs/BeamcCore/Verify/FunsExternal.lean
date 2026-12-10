-- Models of what the extracted post-encoding validator (`encode::verify`, V1.7c) calls but no
-- earlier slice defines.
--
-- * Rust standard-library functions the Aeneas library does not model yet: total definitions.
-- * Production encoder code the validator still calls to re-emit a rule's expected bytes (the
--   `--opaque` items of `scripts/check-verify-extractable.sh`, counted per rule by
--   `OPAQUE_RULES` and `proofs/scripts/top_obligations.py`): Lean `opaque` constants. Nothing is
--   assumed about them (no axioms): a theorem about `verify_encoded` holds for every
--   implementation of these functions, and each turns into a definition when its rule becomes a
--   checker-owned canonical sequence or an extracted definition.
module
public import Aeneas
public import BeamcCore.Verify.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

noncomputable section
open beamc_core BeamcCore.Opt BeamcCore.LowerRt BeamcCore.Mach BeamcCore.Verify

/-- `i16::from(u8)`: always in range. -/
@[rust_fun "core::convert::num::{core::convert::From<i16, u8>}::from"]
def I16.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I16 :=
  IScalar.tryMk .I16 x.val

/-- `i32::from(u16)`: always in range. -/
@[rust_fun "core::convert::num::{core::convert::From<i32, u16>}::from"]
def I32.Insts.CoreConvertFromU16.from (x : Std.U16) : Result Std.I32 :=
  IScalar.tryMk .I32 x.val

/-- `(a, b) == (c, d)`: component-wise, left to right, short-circuiting like Rust's. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq {U : Type _} {T : Type _} (u : core.cmp.PartialEq U U)
    (t : core.cmp.PartialEq T T) (x y : U × T) : Result Bool := do
  let first ← u.eq x.1 y.1
  if first then t.eq x.2 y.2 else ok false

/-- `(a, b) != (c, d)`: the negation of `eq`. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne"]
def Pair.Insts.CoreCmpPartialEqPair.ne {U : Type _} {T : Type _} (u : core.cmp.PartialEq U U)
    (t : core.cmp.PartialEq T T) (x y : U × T) : Result Bool := do
  let e ← Pair.Insts.CoreCmpPartialEqPair.eq u t x y
  ok (!e)

/-- `i64::from(u32)`: always in range. -/
@[rust_fun "core::convert::num::{core::convert::From<i64, u32>}::from"]
def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  IScalar.tryMk .I64 x.val

/-- `String::new()`: the empty string. -/
@[rust_fun "alloc::string::{alloc::string::String}::new"]
def alloc.string.String.new : Result String :=
  ok ""

/-- `usize::next_multiple_of`: panics on a zero divisor; overflow fails as in Aeneas' checked
arithmetic. -/
@[rust_fun "core::num::{usize}::next_multiple_of"]
def core.num.Usize.next_multiple_of (x rhs : Std.Usize) : Result Std.Usize :=
  if rhs.val = 0 then fail .panic
  else UScalar.tryMk .Usize ((x.val + rhs.val - 1) / rhs.val * rhs.val)

/-- `String == String` (Rust `String`s are Lean `String`s: equal text, equal UTF-8 bytes). -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq (s t : String) : Result Bool :=
  ok (s == t)

/-- [beamc_core::abi_names::native_thunk::thunk_symbol]:
    Source: 'crates/beamc-core/src/abi_names/native_thunk.rs', lines 112:0-114:1 -/
opaque abi_names.native_thunk.thunk_symbol : Std.U32 → Result (Option String)

/-- [beamc_core::encode::aarch64::cold_moves::{beamc_core::encode::aarch64::cold_moves::Sites}::new]:
    Source: 'crates/beamc-core/src/encode/aarch64/cold_moves.rs', lines 90:4-92:5 -/
opaque encode.aarch64.cold_moves.Sites.new
  : Std.U32 → Bool → Result encode.aarch64.cold_moves.Sites

/-- [beamc_core::encode::aarch64::cold_moves::{beamc_core::encode::aarch64::cold_moves::Sites}::emit_cold]:
    Source: 'crates/beamc-core/src/encode/aarch64/cold_moves.rs', lines 96:4-101:5 -/
opaque encode.aarch64.cold_moves.Sites.emit_cold
  :
  encode.aarch64.cold_moves.Sites → encode.aarch64.A64Emitter →
    alloc.vec.Vec encode.Relocation → Slice mach.MachOp → Std.Usize →
    Result (Std.Usize × encode.aarch64.cold_moves.Sites ×
    encode.aarch64.A64Emitter × (alloc.vec.Vec encode.Relocation))

/-- [beamc_core::encode::native::switch_stubs::emit_a64_site]:
    Source: 'crates/beamc-core/src/encode/native/switch_stubs.rs', lines 188:0-244:1 -/
opaque encode.native.switch_stubs.emit_a64_site
  :
  encode.aarch64.A64Emitter → alloc.vec.Vec encode.Relocation →
    mach.JumpTable → Result (Std.U32 × encode.aarch64.A64Emitter ×
    (alloc.vec.Vec encode.Relocation))

/-- [beamc_core::encode::export_index]:
    Source: 'crates/beamc-core/src/encode/mod.rs', lines 808:0-820:1 -/
opaque encode.export_index
  :
  Std.Usize → Slice (Std.U32 × Std.U32 × Std.U32 × ssa.FuncId) → Result
    (alloc.vec.Vec Std.U32)

/-- [beamc_core::encode::sym_ref_name]:
    Source: 'crates/beamc-core/src/encode/mod.rs', lines 1362:0-1368:1
    Visibility: public -/
opaque encode.sym_ref_name
  : mach.PhysMachProgram → mach.SymRef → Result String

/-- [beamc_core::encode::serialize_prim]:
    Source: 'crates/beamc-core/src/encode/mod.rs', lines 1647:0-1817:1
    Visibility: public -/
opaque encode.serialize_prim
  :
  ssa.PrimOp → alloc.vec.Vec Std.U8 → Result (Std.U32 × (alloc.vec.Vec
    Std.U8))

/-- [beamc_core::encode::payload_free_prim_opcode]:
    Source: 'crates/beamc-core/src/encode/mod.rs', lines 1821:0-1829:1 -/
opaque encode.payload_free_prim_opcode : ssa.PrimOp → Result (Option Std.U32)

/-- [beamc_core::encode::native::a64_pairs::emit_pair]:
    Source: 'crates/beamc-core/src/encode/native/a64_pairs.rs', lines 84:0-287:1 -/
opaque encode.native.a64_pairs.emit_pair
  :
  encode.aarch64.A64Emitter → encode.aarch64.OpsState → alloc.vec.Vec
    (Std.U32 × Std.U32) → Slice mach.MachOp → Bool → Result (Std.Usize
    × encode.aarch64.A64Emitter × encode.aarch64.OpsState × (alloc.vec.Vec
    (Std.U32 × Std.U32)))

/-- [beamc_core::encode::native::a64_setup::emit_grow_stack]:
    Source: 'crates/beamc-core/src/encode/native/a64_setup.rs', lines 204:0-208:1 -/
opaque encode.native.a64_setup.emit_grow_stack
  :
  encode.aarch64.A64Emitter → alloc.vec.Vec encode.Relocation → Std.U32 →
    Result (encode.aarch64.A64Emitter × (alloc.vec.Vec encode.Relocation))

/-- [beamc_core::encode::native::a64_setup::prim_site]:
    Source: 'crates/beamc-core/src/encode/native/a64_setup.rs', lines 227:0-248:1 -/
opaque encode.native.a64_setup.prim_site
  :
  Slice mach.MachOp → Result (Option (Std.U32 × Std.U64 × Std.U32 ×
    Std.Usize))

/-- [beamc_core::encode::native::a64_setup::emit_prim]:
    Source: 'crates/beamc-core/src/encode/native/a64_setup.rs', lines 250:0-266:1 -/
opaque encode.native.a64_setup.emit_prim
  :
  encode.aarch64.A64Emitter → alloc.vec.Vec encode.Relocation → Slice
    Std.U32 → Std.U64 → Std.U32 → Result (encode.aarch64.A64Emitter ×
    (alloc.vec.Vec encode.Relocation) × (Slice Std.U32))

/-- [beamc_core::encode::native::a64_setup::emit_prim_opcode]:
    Source: 'crates/beamc-core/src/encode/native/a64_setup.rs', lines 268:0-285:1 -/
opaque encode.native.a64_setup.emit_prim_opcode
  :
  encode.aarch64.A64Emitter → alloc.vec.Vec encode.Relocation → Slice
    Std.U32 → Std.U16 → Std.U16 → Std.U32 → Result
    (encode.aarch64.A64Emitter × (alloc.vec.Vec encode.Relocation) × (Slice
    Std.U32))

/-- [beamc_core::encode::native::a64_setup::emit]:
    Source: 'crates/beamc-core/src/encode/native/a64_setup.rs', lines 287:0-317:1 -/
opaque encode.native.a64_setup.emit
  :
  encode.aarch64.A64Emitter → alloc.vec.Vec encode.Relocation → Slice
    Std.U32 → Slice mach.MachOp → Std.U8 → Result (Std.Usize ×
    encode.aarch64.A64Emitter × (alloc.vec.Vec encode.Relocation) × (Slice
    Std.U32))

/-- [beamc_core::encode::native::cold_copies::{beamc_core::encode::native::cold_copies::Sites}::new]:
    Source: 'crates/beamc-core/src/encode/native/cold_copies.rs', lines 115:4-124:5 -/
opaque encode.native.cold_copies.Sites.new
  : Std.U32 → Std.U8 → Result encode.native.cold_copies.Sites

/-- [beamc_core::encode::native::cold_copies::{beamc_core::encode::native::cold_copies::Sites}::sync]:
    Source: 'crates/beamc-core/src/encode/native/cold_copies.rs', lines 150:4-171:5 -/
opaque encode.native.cold_copies.Sites.sync
  :
  encode.native.cold_copies.Sites → Slice mach.MachOp → Std.Usize →
    Result encode.native.cold_copies.Sites

/-- [beamc_core::encode::native::cold_copies::{beamc_core::encode::native::cold_copies::Sites}::emit_checked]:
    Source: 'crates/beamc-core/src/encode/native/cold_copies.rs', lines 174:4-187:5 -/
opaque encode.native.cold_copies.Sites.emit_checked
  :
  encode.native.cold_copies.Sites → encode.x86_64.X86Emitter →
    alloc.vec.Vec encode.Relocation → alloc.vec.Vec
    encode.prim_table.PrimFixup → Slice Std.U32 → Slice mach.MachOp →
    Std.Usize → Slice ssa.PrimOp → Result (Std.Usize ×
    encode.native.cold_copies.Sites × encode.x86_64.X86Emitter ×
    (alloc.vec.Vec encode.Relocation) × (alloc.vec.Vec
    encode.prim_table.PrimFixup) × (Slice Std.U32)) :=
  -- Instance search gives up on this arity; the hidden value is irrelevant (`opaque`).
  fun _ _ _ _ _ _ _ _ => .fail .panic

/-- [beamc_core::encode::native::switch_stubs::emit_x64_site]:
    Source: 'crates/beamc-core/src/encode/native/switch_stubs.rs', lines 117:0-182:1 -/
opaque encode.native.switch_stubs.emit_x64_site
  :
  encode.x86_64.X86Emitter → alloc.vec.Vec encode.Relocation →
    mach.JumpTable → Result (Std.U32 × encode.x86_64.X86Emitter ×
    (alloc.vec.Vec encode.Relocation))

/-- [beamc_core::encode::native::runtime_call]:
    Source: 'crates/beamc-core/src/encode/native.rs', lines 42:0-44:1 -/
opaque encode.native.runtime_call
  : mach.RtSym → Std.U32 → Result mach.MachOp

/-- [beamc_core::encode::native::x86_grow_stack]:
    Source: 'crates/beamc-core/src/encode/native.rs', lines 46:0-51:1 -/
opaque encode.native.x86_grow_stack
  : Std.U32 → Result (Array mach.MachOp 2#usize)

/-- [beamc_core::encode::native::stub_kind]:
    Source: 'crates/beamc-core/src/encode/native.rs', lines 365:0-379:1 -/
opaque encode.native.stub_kind : Str → Result Std.U8

/-- [beamc_core::encode::native::expected_x64_stub]:
    Source: 'crates/beamc-core/src/encode/native.rs', lines 382:0-395:1 -/
opaque encode.native.expected_x64_stub
  :
  encode.x86_64.X86Emitter → alloc.vec.Vec encode.Relocation → Str →
    Std.I64 → encode.prim_table.PrimTable → Result (Bool ×
    encode.x86_64.X86Emitter × (alloc.vec.Vec encode.Relocation))

/-- [beamc_core::encode::native::expected_a64_stub]:
    Source: 'crates/beamc-core/src/encode/native.rs', lines 398:0-411:1 -/
opaque encode.native.expected_a64_stub
  :
  encode.aarch64.A64Emitter → alloc.vec.Vec encode.Relocation → Str →
    Std.I64 → encode.prim_table.PrimTable → Result (Bool ×
    encode.aarch64.A64Emitter × (alloc.vec.Vec encode.Relocation))

/-- [beamc_core::encode::native::a64_cold_start]:
    Source: 'crates/beamc-core/src/encode/native.rs', lines 414:0-416:1 -/
opaque encode.native.a64_cold_start : Slice mach.MachOp → Result Std.Usize
