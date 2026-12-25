/-
The decode projection (`DecodeProj.ProjOk`) of the comparisons `is_lt` 39, `is_ge` 40, `is_eq` 41,
`is_ne` 42, `is_eq_exact` 43 and `is_ne_exact` 44 on any operand the decoder accepts, of `trim` 136,
and of the error opcodes `badmatch` 72, `if_end` 73, `case_end` 74 and `badrecord` 180. As in
`DecodeProjData`, none of these specs is in `LiftAdmit.admittedSpecs` (43 is there with a narrower
shape): the certified build does not admit the opcodes yet.

The comparisons need a fail label that is not 0 (`failShape`): `validate::is_type_test` does not list
them, so the decoder does not check it. `trim` and the errors need nothing.
-/
import BeamcProofs.Top.DecodeProjData

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open private lookupOp from BeamcProofs.Frontend.DecodeShapeOps
open private lowerSingle lowerComparison comparison from BeamcProofs.Frontend.DecodeInstructions

/-! ### The table entries -/

set_option maxRecDepth 4096 in
theorem opInfo_39 : beam.opcodes.op_info 39#u32 = ok (some
    { «name» := toStr "is_lt", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 39#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_40 : beam.opcodes.op_info 40#u32 = ok (some
    { «name» := toStr "is_ge", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 40#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_41 : beam.opcodes.op_info 41#u32 = ok (some
    { «name» := toStr "is_eq", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 41#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_42 : beam.opcodes.op_info 42#u32 = ok (some
    { «name» := toStr "is_ne", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 42#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_43 : beam.opcodes.op_info 43#u32 = ok (some
    { «name» := toStr "is_eq_exact", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 43#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_44 : beam.opcodes.op_info 44#u32 = ok (some
    { «name» := toStr "is_ne_exact", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 44#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_72 : beam.opcodes.op_info 72#u32 = ok (some
    { «name» := toStr "badmatch", arity := 1#u8, spec := toStr "S", obsolete := false }) := by
  apply lookupOp _ 72#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_74 : beam.opcodes.op_info 74#u32 = ok (some
    { «name» := toStr "case_end", arity := 1#u8, spec := toStr "S", obsolete := false }) := by
  apply lookupOp _ 74#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_180 : beam.opcodes.op_info 180#u32 = ok (some
    { «name» := toStr "badrecord", arity := 1#u8, spec := toStr "S", obsolete := false }) := by
  apply lookupOp _ 180#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_S : (toStr "S").val = [83#u8] := by
  decide +kernel

/-! ### Comparisons -/

/-- The operands `[fail, a, b]` of a comparison. -/
theorem Operands.lss {ctx : Context} {d : BeamModule} {ins : BeamInstr} (o : Operands ctx d ins) {X : U32}
    {nm : Str} (hX : ins.opcode.val = X.val) (h0 : beam.opcodes.op_info X =
      ok (some { «name» := nm, arity := 3#u8, spec := toStr "LSS", obsolete := false })) :
    ∃ l a b, ins.args.val = [.Label l, a, b] ∧ IsSource a ∧ IsSource b := by
  obtain ⟨len, kinds⟩ := o.entry hX h0
  obtain ⟨f, a, b, args⟩ := Loader.len3 (by simpa using len)
  obtain ⟨l, rfl⟩ := kind_label (Loader.kindAt spec_LSS kinds 0 (by simp) _ rfl f (by simp [args]))
  exact ⟨l, a, b, args, kind_source (Loader.kindAt spec_LSS kinds 1 (by simp) _ rfl a (by simp [args])),
    kind_source (Loader.kindAt spec_LSS kinds 2 (by simp) _ rfl b (by simp [args]))⟩

/-- The six comparisons `Fail A B`, with a real fail label. -/
theorem proj_compare {n : Nat} (mem : n ∈ [39, 40, 41, 42, 43, 44]) : ProjOk ⟨n, failShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = n := op
  replace shape : failShape ins := shape
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨l, a, b, args, sa, sb⟩ : ∃ l a b, ins.args.val = [.Label l, a, b] ∧ IsSource a ∧ IsSource b := by
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact o.lss (X := 39#u32) (by rw [op]; rfl) opInfo_39
    · exact o.lss (X := 40#u32) (by rw [op]; rfl) opInfo_40
    · exact o.lss (X := 41#u32) (by rw [op]; rfl) opInfo_41
    · exact o.lss (X := 42#u32) (by rw [op]; rfl) opInfo_42
    · exact o.lss (X := 43#u32) (by rw [op]; rfl) opInfo_43
    · exact o.lss (X := 44#u32) (by rw [op]; rfl) opInfo_44
  have nz := shape l (by simp [args])
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (o.label l (by simp [args]) nz)
  simp only [Context.jumpTarget, nz, ↓reduceIte] at ht
  have hf : ctx.failTarget (.Label l) = some (some t) := by simp [Context.failTarget, nz, ht]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.source b (by simp [args]) sb)
  apply Loader.lowerSource_of_lowerInstruction
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lowerInstruction, op, args, lowerSingle, lowerComparison, comparison, hf, hx, hy]

/-! ### `trim` -/

/-- `trim` 136 `N Remaining`. -/
theorem proj_trim : ProjOk ⟨136, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op136 : ins.opcode.val = 136 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 136#u32) (by rw [op136]; rfl) opInfo_136
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  obtain ⟨count, rfl⟩ := kind_unsigned (Loader.kindAt spec_UU kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨rest, rfl⟩ := kind_unsigned (Loader.kindAt spec_UU kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨_, _, _, _, _, ptrim, _⟩ := check_loader_shape_parts o.loader
  refine Loader.frame_lowers ?_ (by simp [op136, Fragment.frameOps])
  simp only [Loader.frameShape, op136, args]
  exact trim_ok_true ptrim op136 count rest (by simp [args]) (by simp [args])

/-! ### Errors -/

theorem lowerSource_of_raise {ctx : Context} {pc : Nat} {ins : BeamInstr}
    (h : (LiftGuard.decodeRaise ctx ins).isSome) : (LiftGuard.lowerSource ctx pc ins).isSome := by
  unfold LiftGuard.lowerSource
  repeat' split
  all_goals simp_all

/-- `badmatch` 72, `case_end` 74 and `badrecord` 180 `Src`. -/
theorem proj_tagged {n : Nat} (which : n = 72 ∨ n = 74 ∨ n = 180) : ProjOk ⟨n, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = n := op
  obtain ⟨len, kinds⟩ : ins.args.val.length = 1 ∧ Loader.Kinds d ins (toStr "S") := by
    rcases which with rfl | rfl | rfl
    · obtain ⟨len, kinds⟩ := o.entry (X := 72#u32) (by rw [op]; rfl) opInfo_72
      exact ⟨by simpa using len, kinds⟩
    · obtain ⟨len, kinds⟩ := o.entry (X := 74#u32) (by rw [op]; rfl) opInfo_74
      exact ⟨by simpa using len, kinds⟩
    · obtain ⟨len, kinds⟩ := o.entry (X := 180#u32) (by rw [op]; rfl) opInfo_180
      exact ⟨by simpa using len, kinds⟩
  obtain ⟨a, args⟩ := Loader.len1 len
  have ka := kind_source (Loader.kindAt spec_S kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) ka)
  apply lowerSource_of_raise
  rcases which with rfl | rfl | rfl <;> simp [LiftGuard.decodeRaise, op, args, hx]

/-- `if_end` 73, no operand. -/
theorem proj_ifEnd : ProjOk ⟨73, anyShape⟩ := by
  intro link m d bytes _ _ _ _ lits _ ctx _ i ins _ op _ pc _
  have op73 : ins.opcode.val = 73 := op
  exact lowerSource_of_raise (by simp [LiftGuard.decodeRaise, op73])

end BeamcProofs.Top.DecodeProj
