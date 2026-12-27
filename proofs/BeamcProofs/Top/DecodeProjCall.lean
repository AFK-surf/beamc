/-
The decode projection (`DecodeProj.ProjOk`) of the remote calls `call_ext` 7 and `call_ext_last` 8 and
of `swap` 169 on any two registers; `DecodeProjFlow.lean` collects them with the other opcodes of
`LiftAdmit.wideOps`.

A remote call needs no shape of its own: the validator bounds its arity by 255
(`DecoderFacts.check_bounds_arity`) and compares it with its import's (`validated_call_ext_arity`).
`decoded_call_ext` collects what it checks; `LiftDirectTails.callsDirect_of_narrow` reads it too.
-/
import BeamcProofs.Top.DecodeProjData
import BeamcProofs.Top.DecoderFacts

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (anyShape)
open private lookupOp from BeamcProofs.Frontend.DecodeShapeOps
open private lowerSingle callExt arguments from BeamcProofs.Frontend.DecodeInstructions
open private kind_import from BeamcProofs.Top.DecodeProj

/-! ### The table entries -/

set_option maxRecDepth 4096 in
theorem opInfo_7 : beam.opcodes.op_info 7#u32 = ok (some
    { «name» := toStr "call_ext", arity := 2#u8, spec := toStr "UI", obsolete := false }) := by
  apply lookupOp _ 7#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_8 : beam.opcodes.op_info 8#u32 = ok (some
    { «name» := toStr "call_ext_last", arity := 3#u8, spec := toStr "UIU", obsolete := false }) := by
  apply lookupOp _ 8#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_112 : beam.opcodes.op_info 112#u32 = ok (some
    { «name» := toStr "apply", arity := 1#u8, spec := toStr "U", obsolete := false }) := by
  apply lookupOp _ 112#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_113 : beam.opcodes.op_info 113#u32 = ok (some
    { «name» := toStr "apply_last", arity := 2#u8, spec := toStr "UU", obsolete := false }) := by
  apply lookupOp _ 113#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_169 : beam.opcodes.op_info 169#u32 = ok (some
    { «name» := toStr "swap", arity := 2#u8, spec := toStr "DD", obsolete := false }) := by
  apply lookupOp _ 169#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_UIU : (toStr "UIU").val = [85#u8, 73#u8, 85#u8] := by
  decide +kernel

theorem spec_DD : (toStr "DD").val = [68#u8, 68#u8] := by
  decide +kernel

/-! ### Imports -/

/-- An operand of kind `I` is an index of the import table. -/
theorem kind_import_below {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 73#u8 a = ok true) :
    ∃ v, a = .Unsigned v ∧ v.val < m.imports.val.length := by
  have h' : (do
      let i1 ← lift (UScalar.cast .U64 (alloc.vec.Vec.len m.imports))
      beam.validate.unsigned_below a i1) = ok true := h
  simp only [lift, bind_ok] at h'
  obtain ⟨v, rfl⟩ := kind_import h
  refine ⟨v, rfl, ?_⟩
  have small := Result.ok_injective (show ok (decide
    (v < UScalar.cast .U64 (alloc.vec.Vec.len m.imports))) = ok true from h')
  have lt : v.val < (UScalar.cast .U64 (alloc.vec.Vec.len m.imports)).val := of_decide_eq_true small
  have size : (alloc.vec.Vec.len m.imports).val = m.imports.val.length := by
    rw [alloc.vec.Vec.len_val]; try rfl
  rw [UScalar.cast_val_eq, size] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.mod_le _ _)

/-- The import a BIF instruction of a narrow module names resolves to two linked atoms. -/
theorem import_resolves {link : Linkage} {m d : BeamModule} (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names) (narrow : TablesNarrow m) {lits : List (Option FullVal)}
    {ctx : Context} (hctx : moduleContext link m lits = some ctx) {index : U64} {e : ImportEntry}
    (found : d.imports.val[index.val]? = some e) :
    ∃ modAtom funAtom, atomId link m e.mod_atom.val = some modAtom ∧ atomId link m e.fun_atom.val = some funAtom ∧
      ctx.link = link ∧ ctx.import index.val = some (modAtom, funAtom, e.arity.val) := by
  obtain ⟨hlink, hmod, _, _⟩ := Loader.context_eq hctx
  have imports : m.imports = d.imports := by rw [hm]; rfl
  rw [← imports] at found
  have named := narrow.imports e (List.mem_of_getElem? found)
  obtain ⟨modAtom, hmodAtom⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn named.1)
  obtain ⟨funAtom, hfunAtom⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn named.2)
  refine ⟨modAtom, funAtom, hmodAtom, hfunAtom, hlink, ?_⟩
  unfold Context.import
  rw [hlink, hmod]
  simp [found, hmodAtom, hfunAtom]

/-! ### Remote calls -/

/-- **A decoded module's remote call**: `call_ext Arity Import` or `call_ext_last Arity Import Dealloc`,
whose import has the call's arity, at most 255. -/
theorem decoded_call_ext {bytes : Slice U8} {m d : BeamModule} (hd : beam.decode_module bytes = ok (.Ok d))
    (hm : m = stripReflection d) {ins : BeamInstr} (mem : ins ∈ m.code.val)
    (op : ins.opcode.val = 7 ∨ ins.opcode.val = 8) :
    ∃ (n i : U64) (rest : List BeamArg) (e : ImportEntry),
      ins.args.val = .Unsigned n :: .Unsigned i :: rest ∧
      (ins.opcode.val = 7 ∧ rest = [] ∨ ins.opcode.val = 8 ∧ ∃ z, rest = [.Unsigned z]) ∧
      m.imports.val[i.val]? = some e ∧ e.arity.val = n.val ∧ n.val ≤ 255 := by
  subst hm
  have memD : ins ∈ d.code.val := mem
  obtain ⟨dv, _, ops⟩ := decode_module_operands hd
  have checked := ops ins memD
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts checked
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  obtain ⟨n, i, rest, args, tail, below⟩ : ∃ (n i : U64) (rest : List BeamArg),
      ins.args.val = .Unsigned n :: .Unsigned i :: rest ∧
      (ins.opcode.val = 7 ∧ rest = [] ∨ ins.opcode.val = 8 ∧ ∃ z, rest = [.Unsigned z]) ∧
      i.val < d.imports.val.length := by
    rcases op with op | op
    · cases Loader.entry_of hoi (X := 7#u32) (by rw [op]; rfl) opInfo_7
      obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
      obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_UI kinds' 0 (by simp) _ rfl a0 (by simp [h]))
      obtain ⟨i, rfl, below⟩ := kind_import_below (Loader.kindAt spec_UI kinds' 1 (by simp) _ rfl a1 (by simp [h]))
      exact ⟨n, i, [], h, .inl ⟨op, rfl⟩, below⟩
    · cases Loader.entry_of hoi (X := 8#u32) (by rw [op]; rfl) opInfo_8
      obtain ⟨a0, a1, a2, h⟩ := Loader.len3 (by simpa using len)
      obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_UIU kinds' 0 (by simp) _ rfl a0 (by simp [h]))
      obtain ⟨i, rfl, below⟩ := kind_import_below (Loader.kindAt spec_UIU kinds' 1 (by simp) _ rfl a1 (by simp [h]))
      obtain ⟨z, rfl⟩ := kind_unsigned (Loader.kindAt spec_UIU kinds' 2 (by simp) _ rfl a2 (by simp [h]))
      exact ⟨n, i, [.Unsigned z], h, .inr ⟨op, z, rfl⟩, below⟩
  obtain ⟨e, found, arity⟩ := validated_call_ext_arity (decode_module_validated hd) memD op
    (a := n) (i := i) (by simp [args]) (by simp [args]) below
  obtain ⟨v, at0, small⟩ := DecoderFacts.check_bounds_arity (NarrowStackY.check_instr_operands_bounds checked)
    (by
      rcases op with h | h
      · exact .inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_CALL_EXT])))))
      · exact .inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_CALL_EXT_LAST])))))))
  obtain rfl : n = v := by simpa [args] using at0
  exact ⟨n, i, rest, e, args, tail, found, arity, by scalar_tac⟩

/-- `call_ext` 7 `Arity Import`. -/
theorem proj_callExt : ProjOk ⟨7, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op _ pc _
  replace op : ins.opcode.val = 7 := op
  obtain ⟨n, index, rest, e, args, tail, found, arity, small⟩ :=
    decoded_call_ext hd hm (List.mem_of_getElem? insAt) (.inl op)
  obtain rfl : rest = [] := by
    rcases tail with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · omega
  have imports : m.imports = d.imports := by rw [hm]; rfl
  obtain ⟨modAtom, funAtom, _, _, _, hi⟩ :=
    import_resolves hm atomsIn narrow hctx (show d.imports.val[index.val]? = some e by rw [← imports]; exact found)
  rw [arity] at hi
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, callExt, hi, arguments, small]

/-- `call_ext_last` 8 `Arity Import Dealloc`. -/
theorem proj_callExtLast : ProjOk ⟨8, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op _ pc _
  replace op : ins.opcode.val = 8 := op
  obtain ⟨n, index, rest, e, args, tail, found, arity, small⟩ :=
    decoded_call_ext hd hm (List.mem_of_getElem? insAt) (.inr op)
  obtain ⟨z, rfl⟩ : ∃ z, rest = [.Unsigned z] := by
    rcases tail with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  have imports : m.imports = d.imports := by rw [hm]; rfl
  obtain ⟨modAtom, funAtom, _, _, _, hi⟩ :=
    import_resolves hm atomsIn narrow hctx (show d.imports.val[index.val]? = some e by rw [← imports]; exact found)
  rw [arity] at hi
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, callExt, hi, arguments, small]

/-! ### The dynamic calls -/

/-- `apply` 112 `Arity`: `validate::check_bounds` bounds the arity by 255. -/
theorem proj_apply : ProjOk ⟨112, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  replace op : ins.opcode.val = 112 := op
  subst hm
  have memD : ins ∈ d.code.val := List.mem_of_getElem? insAt
  obtain ⟨dv, _, ops⟩ := decode_module_operands hd
  have checked := ops ins memD
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts checked
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  cases Loader.entry_of hoi (X := 112#u32) (by rw [op]; rfl) opInfo_112
  obtain ⟨a0, h⟩ := Loader.len1 (by simpa using len)
  obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_U kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨v, at0, small⟩ := DecoderFacts.check_bounds_arity (NarrowStackY.check_instr_operands_bounds checked)
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (UScalar.eq_of_val_eq (by simp [op, beam.opcodes.OP_APPLY])))))))))
  obtain rfl : n = v := by simpa [h] using at0
  have byte : n.val ≤ 255 := by scalar_tac
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, h, lowerSingle, arguments, byte]

/-- `apply_last` 113 `Arity Dealloc`: `validate::check_bounds` bounds the arity by 255. -/
theorem proj_applyLast : ProjOk ⟨113, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  replace op : ins.opcode.val = 113 := op
  subst hm
  have memD : ins ∈ d.code.val := List.mem_of_getElem? insAt
  obtain ⟨dv, _, ops⟩ := decode_module_operands hd
  have checked := ops ins memD
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts checked
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  cases Loader.entry_of hoi (X := 113#u32) (by rw [op]; rfl) opInfo_113
  obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
  obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_UU kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨z, rfl⟩ := kind_unsigned (Loader.kindAt spec_UU kinds' 1 (by simp) _ rfl a1 (by simp [h]))
  obtain ⟨v, at0, small⟩ := DecoderFacts.check_bounds_arity (NarrowStackY.check_instr_operands_bounds checked)
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (UScalar.eq_of_val_eq (by simp [op, beam.opcodes.OP_APPLY_LAST]))))))))))
  obtain rfl : n = v := by simpa [h] using at0
  have byte : n.val ≤ 255 := by scalar_tac
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, h, lowerSingle, arguments, byte]

/-! ### Register exchange -/

/-- `swap` 169 `R1 R2`, any two registers (`proj_swap` is the case of two x registers). -/
theorem proj_swapWide : ProjOk ⟨169, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 169 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 169#u32) (by rw [op]; rfl) opInfo_169
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.dest a (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_DD kinds 0 (by simp) _ rfl a (by simp [args]))))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.dest b (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_DD kinds 1 (by simp) _ rfl b (by simp [args]))))
  exact lowerSource_of_data (by simp [LiftGuard.decodeData, op, args, hx, hy])

/-! ### `send` -/

set_option maxRecDepth 4096 in
theorem opInfo_20 : beam.opcodes.op_info 20#u32 = ok (some
    { «name» := toStr "send", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOp _ 20#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

/-- `send` 20, without operands. -/
theorem proj_send : ProjOk ⟨20, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 20 := op
  obtain ⟨len, -⟩ := o.entry (X := 20#u32) (by rw [op]; rfl) opInfo_20
  have args : ins.args.val = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle]

end BeamcProofs.Top.DecodeProj
