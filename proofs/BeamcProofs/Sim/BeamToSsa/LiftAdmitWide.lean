import BeamcProofs.Sim.BeamToSsa.LiftAdmit
import BeamcProofs.Frontend.DecodeShapeChecks

/-! **The data and test opcodes the certified build accepts beside the admission table.** The opcodes
that move a term, build or read a tuple or a list cell, build a closure, the tests, comparisons and
switches, `trim`, `swap`, `send`, the map instructions `put_map_assoc`, `put_map_exact`, `has_map_fields` and
`get_map_elements`, the remote calls `call_ext` and `call_ext_last`, the dynamic calls `apply` and `apply_last`,
the opcodes that raise `error`, and the BIF instructions
(`ssa::program::data_opcode`), take any operand `beam::validate` accepts, typed
registers, literals and big integers too (a switch's subject is any register), which no entry of
`LiftAdmit.admittedSpecs` does: its operands are F0 operands (its entries of `move`, `make_fun3`, `select_val`,
`select_tuple_arity`, `swap`, `get_hd` and `is_eq_exact` stay as the F0 cases). What the certified build needs of
them is one projection per opcode (`Top/DecodeProjFlow.lean`, `projects_wide`) and one emitter case
(`LiftF0EmitFlow.lean`, `emits_wide`), both for any operands of the shapes below; the lift hop is the
general one (`Top/LiftHopGeneral.lean`).

`Certified` is what `check_narrow` gives of every instruction (`Top/Narrow.lean`,
`narrow_instr_true`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmit

open Aeneas Aeneas.Std beamc_core
open BeamcCore.Lift

/-- The shape every decoded instruction of the opcode has. -/
def anyShape (_ : beam.BeamInstr) : Prop := True

/-- A branch to a real label. -/
def failShape (ins : beam.BeamInstr) : Prop := ∀ l, ins.args.val[0]? = some (.Label l) → l.val ≠ 0

/-- `test_arity` 58 `Fail Src Arity` branches to a real label and its arity fits `u32`. -/
def testArityShape (ins : beam.BeamInstr) : Prop :=
  failShape ins ∧ ∀ n, ins.args.val[2]? = some (.Unsigned n) → n.val ≤ U32.max

/-- The elements of `put_tuple2` are sources (the validator only checks that they are a list). -/
def putTupleShape (ins : beam.BeamInstr) : Prop :=
  ∀ dst values, ins.args.val = [dst, .List values] → ∀ a ∈ values.val, Frontend.IsSource a

/-- A switch on any register, plain or with a type hint (`ssa::program::select_val_narrow`). -/
def selectWideShape : beam.BeamInstr → Prop := selectShape Frontend.IsReg

/-- `make_fun3 Index Dst [Free...]` with free variables that are sources (`ssa::program::make_fun_narrow`);
the validator checks that `Dst` is a register. -/
def makeFunWideShape (ins : beam.BeamInstr) : Prop :=
  ∃ (i : U64) (dst : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [.Unsigned i, dst, .List l] ∧ ∀ a ∈ l.val, Frontend.IsSource a

/-- `put_map_assoc` and `put_map_exact` `Fail Src Dst Live [Key, Value...]` (`ssa::program::put_map_narrow`):
the fail label is 0, so a map that is not one (or an exact key that is missing) raises, and there is at
least one pair of sources. -/
def putMapShape (ins : beam.BeamInstr) : Prop :=
  ∃ (src dst live : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [.Label 0#u32, src, dst, live, .List l] ∧ l.val.length % 2 = 0 ∧ 2 ≤ l.val.length ∧
      ∀ a ∈ l.val, Frontend.IsSource a

/-- `has_map_fields` `Fail Src [Key...]` (`ssa::program::map_keys_narrow`): a real fail label and 1 to
15 keys, each a source. -/
def mapKeysShape (ins : beam.BeamInstr) : Prop :=
  ∃ (f : U32) (src : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [.Label f, src, .List l] ∧ f.val ≠ 0 ∧ 0 < l.val.length ∧ l.val.length ≤ 15 ∧
      ∀ a ∈ l.val, Frontend.IsSource a

/-- `get_map_elements` `Fail Src [Key, Dst...]` (`ssa::program::get_map_narrow`): a real fail label and
at least one pair of a key that is a source and a destination that is a register. -/
def getMapShape (ins : beam.BeamInstr) : Prop :=
  ∃ (f : U32) (src : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [.Label f, src, .List l] ∧ f.val ≠ 0 ∧ l.val.length % 2 = 0 ∧ 2 ≤ l.val.length ∧
      ∀ (k : Nat) (hk : k < l.val.length),
        (k % 2 = 0 → Frontend.IsSource l.val[k]) ∧ (k % 2 = 1 → Frontend.IsReg l.val[k])

/-- `bs_create_bin Fail Heap Live Unit Dst [Seg...]` (`ssa::program::bs_create_bin_narrow`): fail
label 0, so an error is raised, an unsigned live count, a unit fitting `u32`, and a segment list
whose length is a multiple of 6. -/
def bsCreateBinShape (ins : beam.BeamInstr) : Prop :=
  ∃ (heap : beam.BeamArg) (live unit : U64) (dst : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [.Label 0#u32, heap, .Unsigned live, .Unsigned unit, dst, .List l] ∧
      unit.val ≤ U32.max ∧ l.val.length % 6 = 0

/-- `update_record Hint Size Src Dst [Pos, Val...]` (`ssa::program::update_record_narrow`): an atom
hint, a size fitting `u32`, a source operand and at least one pair of a 1-based `Unsigned` position
within `size` and a source value. -/
def updateRecordShape (ins : beam.BeamInstr) : Prop :=
  ∃ (i : U32) (size : U64) (src dst : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [.Atom i, .Unsigned size, src, dst, .List l] ∧
      size.val ≤ U32.max ∧ Frontend.IsSource src ∧ l.val.length % 2 = 0 ∧ 2 ≤ l.val.length ∧
      ∀ (k : Nat) (hk : k < l.val.length),
        (k % 2 = 0 → ∃ v : U64, l.val[k] = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val) ∧
          (k % 2 = 1 → Frontend.IsSource l.val[k])

/-- A BIF call whose error is raised: its fail label is 0, so the lifter emits no failure edge. -/
def noFailShape (ins : beam.BeamInstr) : Prop := ins.args.val[0]? = some (.Label 0#u32)

/-- A BIF call whose fail operand is a label (`0` raises or enters a `try` handler; a non-zero
label jumps through a parameterless trampoline to that label's block). -/
def labelFailShape (ins : beam.BeamInstr) : Prop := ∃ l, ins.args.val[0]? = some (.Label l)

/-- The BIF instructions of `ssa::program::bif_opcode`: `bif0` 9, `bif1` 10, `bif2` 11, `bif3` 185,
`gc_bif1` 124, `gc_bif2` 125 and `gc_bif3` 152. -/
def bifOpcodes : List Nat := [9, 10, 11, 185, 124, 125, 152]

/-- The opcodes of `ssa::program::data_opcode`: the type tests, `test_arity` 58, `is_tagged_tuple`
159, `get_list` 65, `get_tuple_element` 66, `put_list` 69, `get_hd` 162, `get_tl` 163,
`put_tuple2` 164, the comparisons 39–44, `trim` 136, `badmatch` 72, `if_end` 73, `case_end` 74,
`badrecord` 180, the BIF instructions (`bifOpcodes`), the remote calls `call_ext` 7 and
`call_ext_last` 8, `swap` 169, `move` 64, `make_fun3` 171, `select_val` 59, `select_tuple_arity` 60,
`is_map` 156, `apply` 112, `apply_last` 113, `put_map_assoc` 154, `put_map_exact` 155, `has_map_fields` 157,
`get_map_elements` 158, `update_record` 181, `send` 20, `try` 104, `try_end` 105, `try_case` 106,
`try_case_end` 107 and `raise` 108. -/
def wideOps : List U16 :=
  [45#u16, 46#u16, 47#u16, 48#u16, 49#u16, 50#u16, 51#u16, 52#u16, 53#u16, 55#u16, 56#u16, 57#u16,
    77#u16, 114#u16, 129#u16, 58#u16, 159#u16, 65#u16, 66#u16, 69#u16, 162#u16, 163#u16, 164#u16,
    39#u16, 40#u16, 41#u16, 42#u16, 43#u16, 44#u16, 136#u16, 72#u16, 73#u16, 74#u16, 180#u16,
    9#u16, 10#u16, 11#u16, 185#u16, 124#u16, 125#u16, 152#u16, 7#u16, 8#u16, 169#u16,
    64#u16, 171#u16, 59#u16, 60#u16, 156#u16, 112#u16, 113#u16,
    154#u16, 155#u16, 157#u16, 158#u16, 177#u16, 181#u16, 20#u16,
    104#u16, 105#u16, 106#u16, 107#u16, 108#u16, 115#u16]

/-- `wideOps` as numbers. -/
def wideOpcodes : List Nat :=
  [45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 77, 114, 129, 58, 159, 65, 66, 69, 162, 163, 164,
    39, 40, 41, 42, 43, 44, 136, 72, 73, 74, 180, 9, 10, 11, 185, 124, 125, 152, 7, 8, 169,
    64, 171, 59, 60, 156, 112, 113, 154, 155, 157, 158, 177, 181, 20, 104, 105, 106, 107, 108, 115]

/-- What `ssa::program::data_narrow` checks of an opcode's operands. The comparisons are the opcodes
up to 44 that are neither a remote call, a `send` nor a BIF instruction. -/
def wideShape (op : Nat) : beam.BeamInstr → Prop :=
  if op = 9 ∨ op = 7 ∨ op = 8 ∨ op = 20 then anyShape
  else if op ∈ bifOpcodes then labelFailShape
  else if op ≤ 44 ∨ op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 156 then failShape
  else if op = 58 then testArityShape
  else if op = 59 ∨ op = 60 then selectWideShape
  else if op = 164 then putTupleShape
  else if op = 171 then makeFunWideShape
  else if op = 154 ∨ op = 155 then putMapShape
  else if op = 157 then mapKeysShape
  else if op = 158 then getMapShape
  else if op = 177 then bsCreateBinShape
  else if op = 181 then updateRecordShape
  else anyShape

theorem wide_val {op : U16} (mem : op ∈ wideOps) : op.val ∈ wideOpcodes := by
  simp only [wideOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wideOpcodes]

theorem wide_of_val {op : U16} (mem : op.val ∈ wideOpcodes) : op ∈ wideOps := by
  have lit : ∀ {x : U16}, x ∈ wideOps → op.val = x.val → op ∈ wideOps := fun inside same => by
    rwa [UScalar.eq_of_val_eq same]
  simp only [wideOpcodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact lit (x := 45#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 46#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 47#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 48#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 49#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 50#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 51#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 52#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 53#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 55#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 56#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 57#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 77#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 114#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 129#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 58#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 159#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 65#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 66#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 69#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 162#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 163#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 164#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 39#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 40#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 41#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 42#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 43#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 44#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 136#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 72#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 73#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 74#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 180#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 9#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 10#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 11#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 185#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 124#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 125#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 152#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 7#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 8#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 169#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 64#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 171#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 59#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 60#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 156#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 112#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 113#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 154#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 155#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 157#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 158#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 177#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 181#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 20#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 104#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 105#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 106#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 107#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 108#u16) (by simp [wideOps]) (by simp [h])
  · exact lit (x := 115#u16) (by simp [wideOps]) (by simp [h])

/-- **An instruction the certified build accepts**: an admitted one, or one of `wideOps`
with its shape. -/
def Certified (ins : beam.BeamInstr) : Prop :=
  Admitted ins ∨ (ins.opcode ∈ wideOps ∧ wideShape ins.opcode.val ins)

namespace Certified

variable {ins : beam.BeamInstr}

/-- An accepted instruction of another opcode is admitted. -/
theorem admitted (h : Certified ins) (out : ins.opcode ∉ wideOps) : Admitted ins :=
  h.resolve_right fun wide => out wide.1

/-- The same, at a named opcode. -/
theorem admitted_at (h : Certified ins) {op : U16} (is : ins.opcode = op) (out : op ∉ wideOps) : Admitted ins :=
  h.admitted (by rw [is]; exact out)

theorem opcode_mem (h : Certified ins) :
    ins.opcode.val ∈ admittedSpecs.map OpSpec.opcode ∨ ins.opcode.val ∈ wideOpcodes :=
  h.imp Admitted.opcode_mem fun wide => wide_val wide.1

/-- An accepted `make_fun3`. -/
theorem makeFun (h : Certified ins) (op : ins.opcode = 171#u16) : makeFunWideShape ins := by
  rcases h with h | ⟨_, shape⟩
  · obtain ⟨i, r, l, args, free⟩ := h.makeFun op
    exact ⟨i, .XReg r, l, args, fun a mem => by
      have src := free a mem
      cases a <;> simp_all [LiftF0Rows.F0SrcX, Frontend.IsSource]⟩
  · simpa [wideShape, bifOpcodes, op] using shape

end Certified

end BeamcProofs.Sim.BeamToSsa.LiftAdmit
