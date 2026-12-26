/-
The modelled fragment (`SCOPE-FRAGMENT`): which decoded modules the reference front end
(`LiftGuard.projectSource`) is expected to accept. Each conjunct of `InFragment` is one
`SCOPE-FRAGMENT` row of `top-obligations.sh`; proving `DECODE-PROJ` from `InFragment` is the
remaining obligation.
-/
import BeamcProofs.Sim.BeamToSsa.LiftGuard

namespace BeamcProofs.Top.Fragment

open Aeneas.Std BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa

/-- Every instruction of `m` whose opcode is in `ops` lowers under the reference front end
(`LiftGuard.lowerSource`, the per-instruction step of both `projectModule` and
`extendedModule`). The quantifier ranges over **all** of `m.code`, reachable or not: the reference
front end lowers every entry. For a group with no reference branch this says that no opcode of
the group occurs. -/
def GroupLowers (link : Frontend.Linkage) (m : beamc_core.beam.BeamModule)
    (literals : List (Option FullVal)) (ops : List Nat) : Prop :=
  ∀ ctx, Frontend.moduleContext link m literals = some ctx →
    ∀ (index : Nat) (ins : beamc_core.beam.BeamInstr), m.code.val[index]? = some ins →
      ins.opcode.val ∈ ops →
      ∀ pc : Nat, ctx.offsets[index]? = some pc → (LiftGuard.lowerSource ctx pc ins).isSome

/-! ### Opcode groups the production lifter accepts and the reference front end has no branch
for (measured on OTP 29.1.2: modules of `stdlib` / of all OTP applications using the group) -/

/-- `F1` frame: `allocate_heap` 13, `trim` 136, `init_yregs` 172 (stdlib 89/98 use one). -/
def frameOps : List Nat := [13, 136, 172]
-- `allocate_zero` 14 and `allocate_heap_zero` 15 are obsolete (`genop.tab:113,124`): the
-- OTP 29.1.2 loader refuses a module that uses them (`beam_load.c:593-605`), and so does
-- `beam::validate` (`OpInfo.obsolete`). No `InFragment` field covers them; that a refused module
-- has no `CompileSpec` is part of the DECODE row's `compile_program Ok => LoaderShape`.
/-- `F2` type tests: `is_integer` 45, `is_float` 46, `is_number` 47, `is_pid` 49,
`is_reference` 50, `is_port` 51, `is_binary` 53, `is_list` 55, `is_function` 77,
`is_boolean` 114, `is_function2` 115, `is_bitstr` 129, `is_tagged_tuple` 159,
`is_any_native_record` 186, `is_native_record` 187, `is_record_accessible` 190. -/
def typeTestOps : List Nat := [45, 46, 47, 49, 50, 51, 53, 55, 77, 114, 115, 129, 159, 186, 187, 190]
/-- `F3` floats: `fmove` 96, `fconv` 97, `fadd` 98, `fsub` 99, `fmul` 100, `fdiv` 101,
`fnegate` 102 (reference semantics modelled; lift coverage is `LiftHopGeneral.liftHop_of_shape`).
`fclearerror` 94 and `fcheckerror` 95 are obsolete: the OTP 29 loader refuses them
(`beam_load.c`), so the reference front end refuses them too, a faithful refusal and no row. -/
def floatOps : List Nat := [96, 97, 98, 99, 100, 101, 102]
/-- `F4` tuples and records: `set_tuple_element` 67, `get_record_field` 191 (reference
semantics modelled; lift coverage is `LiftHopGeneral.liftHop_of_shape`). -/
def tupleRecordOps : List Nat := [67, 191]
/-- `F5` bit syntax: `bs_get_float2` 118, `bs_init_writable` 133, `bs_get_utf8` 138,
`bs_skip_utf8` 139, `bs_get_utf16` 140, `bs_skip_utf16` 141, `bs_get_utf32` 142,
`bs_skip_utf32` 143 (reference semantics modelled; lift coverage is `LiftHopGeneral.liftHop_of_shape`). UTF
segment construction in `bs_create_bin` and the obsolete `bs_put_utf*` / `bs_utf*_size` are
not part of this group. -/
def bitOps : List Nat := [118, 133, 138, 139, 140, 141, 142, 143]
/-- `F6` receive: `timeout` 22. -/
def timeoutOps : List Nat := [22]
/-- `F7` metadata: `on_load` 149, `nif_start` 179. -/
def metadataOps : List Nat := [149, 179]

/-! ### Opcodes the reference front end decodes only for some operand shapes the lifter accepts -/

/-- `S1` `test_heap` 16 with an allocation list (reference: `[Unsigned, Unsigned]` only). -/
def testHeapOps : List Nat := [16]
/-- `S2` `bs_start_match4` 170 whose fail operand is an atom other than `no_fail`; `resume`
is modelled as `no_fail`, a start without a failure label (OTP's validator requires a match context there). -/
def startMatchOps : List Nat := [170]
/-- `S3` bit-syntax flags: `native` (16) is modelled as the host's little-endian order; flag
bits outside {2, 4, 16} and improper flag lists are not: `bs_get_integer2` 117,
`bs_get_binary2` 119, `bs_skip_bits2` 120. -/
def bitFlagsOps : List Nat := [117, 119, 120]
/-- `S4` `bs_create_bin` 177: an integer-literal unit, a literal `all` size and the
`system_limit` sizes are modelled; flags as in `S3`. -/
def createBinOps : List Nat := [177]
/-- `S5` `bs_match` 182: flags as in `S3`. An `=:=` value ≥ 2^width is refused on purpose:
the OTP loader merges adjacent `=:=` commands and such a value changes the merged test, and
erlc does not produce it (a faithful refusal). -/
def bsMatchOps : List Nat := [182]
/-- `S6` `put_record` 189: updates (whatever the id), local creation and `{M, N}` creation are
modelled; another module's record is resolved against the whole program's declarations when
`LiftSourceNames.projectModules` links the modules. A local creation of a record missing from
`Recs` is refused. -/
def putRecordOps : List Nat := [189]
/-- `S7` odd-length field lists: `put_map_assoc` 154, `put_map_exact` 155,
`get_map_elements` 158, `update_record` 181, `get_record_elements` 188. -/
def fieldListOps : List Nat := [154, 155, 158, 181, 188]

/-- `G4-try` handler heads: the label a `try` (104) names is immediately followed by
`try_case` (106), the label a `catch` (62) names by `catch_end` (63); a `line` in between does
not count (the reference semantics lands a handler on the label and the next instruction). The
certified build checks it (`beam::validate::check_fragment`); OTP's `beam_validator` demands it
of the compiler's output, the loader does not check it. -/
def HandlerHeads (m : beamc_core.beam.BeamModule) : Prop :=
  ∀ (i j : Nat) (ins lab : beamc_core.beam.BeamInstr) (l : U32) (n : U64),
    m.code.val[i]? = some ins → (ins.opcode.val = 104 ∨ ins.opcode.val = 62) →
    ins.args.val[1]? = some (.Label l) →
    m.code.val[j]? = some lab → lab.opcode.val = 1 → lab.args.val[0]? = some (.Unsigned n) →
    n.val = l.val →
    ∃ next, m.code.val[j + 1]? = some next ∧
      next.opcode.val = if ins.opcode.val = 104 then 106 else 63

/-- A decoded module inside the modelled fragment. One field per `SCOPE-FRAGMENT` row. -/
structure InFragment (link : Frontend.Linkage) (m : beamc_core.beam.BeamModule)
    (literals : List (Option FullVal)) : Prop where
  frame : GroupLowers link m literals frameOps
  typeTests : GroupLowers link m literals typeTestOps
  floats : GroupLowers link m literals floatOps
  tupleRecord : GroupLowers link m literals tupleRecordOps
  bits : GroupLowers link m literals bitOps
  timeout : GroupLowers link m literals timeoutOps
  metadata : GroupLowers link m literals metadataOps
  testHeap : GroupLowers link m literals testHeapOps
  startMatch : GroupLowers link m literals startMatchOps
  bitFlags : GroupLowers link m literals bitFlagsOps
  createBin : GroupLowers link m literals createBinOps
  bsMatch : GroupLowers link m literals bsMatchOps
  putRecord : GroupLowers link m literals putRecordOps
  fieldLists : GroupLowers link m literals fieldListOps
  /-- `U1` AtU8 names are distinct (not checked by `validate_module`). -/
  atomsUnique : m.atoms.val.Nodup
  /-- `U2` ExpT keys `(name, arity)` are distinct. -/
  exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup
  /-- `U3` FunT `index` fields are distinct. -/
  funIndexUnique : (m.funs.val.map fun f => f.index.val).Nodup
  /-- `U4` FunT entry labels are distinct (else two closure identities get one `FuncId`). -/
  funLabelUnique : (m.funs.val.map fun f => f.label.val).Nodup
  /-- `U5` Recs names, and the field names of each record, are distinct. -/
  recordsUnique : (m.records.val.map fun r => r.name_atom.val).Nodup ∧
    ∀ r ∈ m.records.val, (r.field_atoms.val.map (·.val)).Nodup
  /-- `G4-try` handler heads (`HandlerHeads`). -/
  handlerHeads : HandlerHeads m

end BeamcProofs.Top.Fragment
