/-
The decode projection (`DecodeProj.ProjOk`) of the comparisons `is_lt` 39, `is_ge` 40, `is_eq` 41,
`is_ne` 42, `is_eq_exact` 43 and `is_ne_exact` 44 on any operand the decoder accepts, of `trim` 136,
of the error opcodes `badmatch` 72, `if_end` 73, `case_end` 74 and `badrecord` 180, of `move` 64,
`make_fun3` 171, the switches `select_val` 59 and `select_tuple_arity` 60 on any register, `is_map` 156, the map instructions
`put_map_assoc` 154, `put_map_exact` 155, `has_map_fields` 157 and `get_map_elements` 158, and of the BIF
instructions `bif0`–`bif3` 9, 10, 11, 185 and `gc_bif1`–`gc_bif3` 124, 125, 152. With
`DecodeProjData` and `DecodeProjCall` these are the opcodes the certified build accepts (`LiftAdmit.wideOps`) beside the
admission table (`LiftAdmit.admittedSpecs`, `projects_all`): `projects_wide`. Together they give
`DECODE-PROJ` in the certified build (`CompileSpec.sourceProjects`).

The comparisons need a fail label that is not 0 (`failShape`): `validate::is_type_test` does not list
them, so the decoder does not check it. `trim` and the errors need nothing. A BIF instruction with
operands has fail label 0 (`noFailShape`), and the validator checked its operand count against its
import (`validated_bif_arity`); the import of a `bif0` is one of the two the reference front end takes
(`TablesNarrow.bif0`).
-/
import BeamcProofs.Top.DecodeProjCall
import BeamcProofs.Top.FragmentLists

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (anyShape failShape noFailShape labelFailShape makeFunWideShape selectWideShape putMapShape
  mapKeysShape getMapShape updateRecordShape Certified wideOps wideOpcodes wideShape
  wide_val)
open private lookupOp from BeamcProofs.Frontend.DecodeShapeOps
open private lowerSingle lowerBits lowerStructured lowerComparison comparison pairs lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions
open private kind_import selectCases_isSome from BeamcProofs.Top.DecodeProj
open private mapM_some failTarget_of from BeamcProofs.Top.DecodeProjData
open private decodeTypeGuardKind selectCases from BeamcProofs.Sim.BeamToSsa.LiftGuard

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

/-! ### BIF instructions -/

set_option maxRecDepth 4096 in
theorem opInfo_9 : beam.opcodes.op_info 9#u32 = ok (some
    { «name» := toStr "bif0", arity := 2#u8, spec := toStr "ID", obsolete := false }) := by
  apply lookupOp _ 9#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_10 : beam.opcodes.op_info 10#u32 = ok (some
    { «name» := toStr "bif1", arity := 4#u8, spec := toStr "LISD", obsolete := false }) := by
  apply lookupOp _ 10#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_11 : beam.opcodes.op_info 11#u32 = ok (some
    { «name» := toStr "bif2", arity := 5#u8, spec := toStr "LISSD", obsolete := false }) := by
  apply lookupOp _ 11#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_185 : beam.opcodes.op_info 185#u32 = ok (some
    { «name» := toStr "bif3", arity := 6#u8, spec := toStr "LISSSD", obsolete := false }) := by
  apply lookupOp _ 185#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_124 : beam.opcodes.op_info 124#u32 = ok (some
    { «name» := toStr "gc_bif1", arity := 5#u8, spec := toStr "LUISD", obsolete := false }) := by
  apply lookupOp _ 124#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_125 : beam.opcodes.op_info 125#u32 = ok (some
    { «name» := toStr "gc_bif2", arity := 6#u8, spec := toStr "LUISSD", obsolete := false }) := by
  apply lookupOp _ 125#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_152 : beam.opcodes.op_info 152#u32 = ok (some
    { «name» := toStr "gc_bif3", arity := 7#u8, spec := toStr "LUISSSD", obsolete := false }) := by
  apply lookupOp _ 152#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_ID : (toStr "ID").val = [73#u8, 68#u8] := by
  decide +kernel

theorem spec_LISD : (toStr "LISD").val = [76#u8, 73#u8, 83#u8, 68#u8] := by
  decide +kernel

theorem spec_LISSD : (toStr "LISSD").val = [76#u8, 73#u8, 83#u8, 83#u8, 68#u8] := by
  decide +kernel

theorem spec_LISSSD : (toStr "LISSSD").val = [76#u8, 73#u8, 83#u8, 83#u8, 83#u8, 68#u8] := by
  decide +kernel

theorem spec_LUISD : (toStr "LUISD").val = [76#u8, 85#u8, 73#u8, 83#u8, 68#u8] := by
  decide +kernel

theorem spec_LUISSD : (toStr "LUISSD").val = [76#u8, 85#u8, 73#u8, 83#u8, 83#u8, 68#u8] := by
  decide +kernel

theorem spec_LUISSSD : (toStr "LUISSSD").val = [76#u8, 85#u8, 73#u8, 83#u8, 83#u8, 83#u8, 68#u8] := by
  decide +kernel

private theorem len6 {α} {l : List α} (h : l.length = 6) : ∃ a b c e f g, l = [a, b, c, e, f, g] := by
  match l, h with
  | [a, b, c, e, f, g], _ => exact ⟨a, b, c, e, f, g, rfl⟩

/-- `lowerBif` succeeds when the operand count is the import's arity and the operands resolve. -/
theorem lower_bif_isSome {link : Linkage} {m d : BeamModule} (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names) (narrow : TablesNarrow m) {lits : List (Option FullVal)}
    {ctx : Context} (hctx : moduleContext link m lits = some ctx) {index : U64} {e : ImportEntry}
    (found : d.imports.val[index.val]? = some e) {args : List BeamArg} {dst : BeamArg} {srcs : List FullBeam.Src}
    {r : Nat} (count : args.length = e.arity.val) (sources : args.mapM ctx.src = some srcs)
    (dest : register dst = some r) (fail : Option Nat := none) : (lowerBif ctx fail index args dst).isSome := by
  obtain ⟨modAtom, funAtom, hmod, hfun, hlink, hi⟩ := import_resolves hm atomsIn narrow hctx found
  obtain ⟨modText, _, modName⟩ := atomId_resolves hmod
  obtain ⟨funText, _, funName⟩ := atomId_resolves hfun
  rw [← hlink] at modName funName
  simp [lowerBif, hi, count, modName, funName, sources, dest]

/-- `bif0` 9: `erlang:self/0` or `erlang:node/0` (`TablesNarrow.bif0`). -/
theorem proj_bif0 : ProjOk ⟨9, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op _ pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 9 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 9#u32) (by rw [op]; rfl) opInfo_9
  obtain ⟨index, dst, args⟩ := Loader.len2 (by simpa using len)
  obtain ⟨index, rfl⟩ := kind_import (Loader.kindAt spec_ID kinds 0 (by simp) _ rfl index (by simp [args]))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_ID kinds 1 (by simp) _ rfl dst (by simp [args]))))
  obtain ⟨e, funText, found, nullary, modAt, funAt, which⟩ := narrow.bif0 ins mem op index dst args
  have imports : m.imports = d.imports := by rw [hm]; rfl
  obtain ⟨modAtom, funAtom, hmod, hfun, hlink, hi⟩ :=
    import_resolves hm atomsIn narrow hctx (show d.imports.val[index.val]? = some e by rw [← imports]; exact found)
  obtain ⟨modText', modAt', modName⟩ := atomId_resolves hmod
  obtain ⟨funText', funAt', funName⟩ := atomId_resolves hfun
  obtain rfl := Option.some.inj (modAt.symm.trans modAt')
  obtain rfl := Option.some.inj (funAt.symm.trans funAt')
  rw [← hlink] at modName funName
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, lowerBif0, hi, nullary, modName, funName, which, hr]

private theorem failTarget_label_isSome {ctx : Context} {l : U32}
    (ol : l.val ≠ 0 → (ctx.jumpTarget (.Label l)).isSome) :
    (ctx.failTarget (.Label l)).isSome := by
  by_cases hz : l.val = 0
  · simp [Context.failTarget, hz]
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (ol hz)
    simp only [Context.jumpTarget, hz, ↓reduceIte] at ht
    simp [Context.failTarget, hz, ht]

/-- `bif1` 10, whose fail operand is a label (`0` or non-zero). -/
theorem proj_bif1 : ProjOk ⟨10, labelFailShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 10 := op
  obtain ⟨l, shape⟩ := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 10#u32) (by rw [op]; rfl) opInfo_10
  obtain ⟨fail, index, x, dst, args⟩ := Loader.len4 (by simpa using len)
  obtain rfl : fail = .Label l := by simpa [args] using shape
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨index, rfl, below⟩ := kind_import_below
    (Loader.kindAt spec_LISD kinds 1 (by simp) _ rfl index (by simp [args]))
  obtain ⟨sx, hx⟩ := Option.isSome_iff_exists.mp (o.source x (by simp [args])
    (kind_source (Loader.kindAt spec_LISD kinds 2 (by simp) _ rfl x (by simp [args]))))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_LISD kinds 3 (by simp) _ rfl dst (by simp [args]))))
  have code : m.code = d.code := by rw [hm]; rfl
  obtain ⟨e, found, count⟩ := validated_bif_arity (decode_module_validated hd) (by rw [← code]; exact mem)
    (by simp [op]) (i := index) (by simp [args]) below
  have arity : e.arity.val = 1 := by
    rw [args] at count
    simp at count
    omega
  obtain ⟨row, lowered⟩ := Option.isSome_iff_exists.mp (lower_bif_isSome hm atomsIn narrow hctx found
    (args := [x]) (srcs := [sx]) (by simp [arity]) (by simp [hx]) hr (fail := ft))
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, hft, lowered]

/-- `bif2` 11, whose fail operand is a label (`0` or non-zero). -/
theorem proj_bif2 : ProjOk ⟨11, labelFailShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 11 := op
  obtain ⟨l, shape⟩ := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 11#u32) (by rw [op]; rfl) opInfo_11
  obtain ⟨fail, index, x, y, dst, args⟩ := Loader.len5 (by simpa using len)
  obtain rfl : fail = .Label l := by simpa [args] using shape
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨index, rfl, below⟩ := kind_import_below
    (Loader.kindAt spec_LISSD kinds 1 (by simp) _ rfl index (by simp [args]))
  obtain ⟨sx, hx⟩ := Option.isSome_iff_exists.mp (o.source x (by simp [args])
    (kind_source (Loader.kindAt spec_LISSD kinds 2 (by simp) _ rfl x (by simp [args]))))
  obtain ⟨sy, hy⟩ := Option.isSome_iff_exists.mp (o.source y (by simp [args])
    (kind_source (Loader.kindAt spec_LISSD kinds 3 (by simp) _ rfl y (by simp [args]))))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_LISSD kinds 4 (by simp) _ rfl dst (by simp [args]))))
  have code : m.code = d.code := by rw [hm]; rfl
  obtain ⟨e, found, count⟩ := validated_bif_arity (decode_module_validated hd) (by rw [← code]; exact mem)
    (by simp [op]) (i := index) (by simp [args]) below
  have arity : e.arity.val = 2 := by
    rw [args] at count
    simp at count
    omega
  obtain ⟨row, lowered⟩ := Option.isSome_iff_exists.mp (lower_bif_isSome hm atomsIn narrow hctx found
    (args := [x, y]) (srcs := [sx, sy]) (by simp [arity]) (by simp [hx, hy]) hr (fail := ft))
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, hft, lowered]

/-- `bif3` 185, whose fail operand is a label (`0` or non-zero). -/
theorem proj_bif3 : ProjOk ⟨185, labelFailShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 185 := op
  obtain ⟨l, shape⟩ := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 185#u32) (by rw [op]; rfl) opInfo_185
  obtain ⟨fail, index, x, y, z, dst, args⟩ := len6 (by simpa using len)
  obtain rfl : fail = .Label l := by simpa [args] using shape
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨index, rfl, below⟩ := kind_import_below
    (Loader.kindAt spec_LISSSD kinds 1 (by simp) _ rfl index (by simp [args]))
  obtain ⟨sx, hx⟩ := Option.isSome_iff_exists.mp (o.source x (by simp [args])
    (kind_source (Loader.kindAt spec_LISSSD kinds 2 (by simp) _ rfl x (by simp [args]))))
  obtain ⟨sy, hy⟩ := Option.isSome_iff_exists.mp (o.source y (by simp [args])
    (kind_source (Loader.kindAt spec_LISSSD kinds 3 (by simp) _ rfl y (by simp [args]))))
  obtain ⟨sz, hz⟩ := Option.isSome_iff_exists.mp (o.source z (by simp [args])
    (kind_source (Loader.kindAt spec_LISSSD kinds 4 (by simp) _ rfl z (by simp [args]))))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_LISSSD kinds 5 (by simp) _ rfl dst (by simp [args]))))
  have code : m.code = d.code := by rw [hm]; rfl
  obtain ⟨e, found, count⟩ := validated_bif_arity (decode_module_validated hd) (by rw [← code]; exact mem)
    (by simp [op]) (i := index) (by simp [args]) below
  have arity : e.arity.val = 3 := by
    rw [args] at count
    simp at count
    omega
  obtain ⟨row, lowered⟩ := Option.isSome_iff_exists.mp (lower_bif_isSome hm atomsIn narrow hctx found
    (args := [x, y, z]) (srcs := [sx, sy, sz]) (by simp [arity]) (by simp [hx, hy, hz]) hr (fail := ft))
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, hft, lowered]

/-- `gc_bif1` 124, whose fail operand is a label (`0` or non-zero). -/
theorem proj_gcBif1 : ProjOk ⟨124, labelFailShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 124 := op
  obtain ⟨l, shape⟩ := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 124#u32) (by rw [op]; rfl) opInfo_124
  obtain ⟨fail, live, index, x, dst, args⟩ := Loader.len5 (by simpa using len)
  obtain rfl : fail = .Label l := by simpa [args] using shape
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨live, rfl⟩ := kind_unsigned (Loader.kindAt spec_LUISD kinds 1 (by simp) _ rfl live (by simp [args]))
  obtain ⟨index, rfl, below⟩ := kind_import_below
    (Loader.kindAt spec_LUISD kinds 2 (by simp) _ rfl index (by simp [args]))
  obtain ⟨sx, hx⟩ := Option.isSome_iff_exists.mp (o.source x (by simp [args])
    (kind_source (Loader.kindAt spec_LUISD kinds 3 (by simp) _ rfl x (by simp [args]))))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_LUISD kinds 4 (by simp) _ rfl dst (by simp [args]))))
  have code : m.code = d.code := by rw [hm]; rfl
  obtain ⟨e, found, count⟩ := validated_gc_bif_arity (decode_module_validated hd) (by rw [← code]; exact mem)
    (by simp [op]) (i := index) (by simp [args]) below
  have arity : e.arity.val = 1 := by
    rw [args] at count
    simp at count
    omega
  obtain ⟨row, lowered⟩ := Option.isSome_iff_exists.mp (lower_bif_isSome hm atomsIn narrow hctx found
    (args := [x]) (srcs := [sx]) (by simp [arity]) (by simp [hx]) hr (fail := ft))
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, hft, lowered]

/-- `gc_bif2` 125, whose fail operand is a label (`0` or non-zero). -/
theorem proj_gcBif2 : ProjOk ⟨125, labelFailShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 125 := op
  obtain ⟨l, shape⟩ := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 125#u32) (by rw [op]; rfl) opInfo_125
  obtain ⟨fail, live, index, x, y, dst, args⟩ := len6 (by simpa using len)
  obtain rfl : fail = .Label l := by simpa [args] using shape
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨live, rfl⟩ := kind_unsigned (Loader.kindAt spec_LUISSD kinds 1 (by simp) _ rfl live (by simp [args]))
  obtain ⟨index, rfl, below⟩ := kind_import_below
    (Loader.kindAt spec_LUISSD kinds 2 (by simp) _ rfl index (by simp [args]))
  obtain ⟨sx, hx⟩ := Option.isSome_iff_exists.mp (o.source x (by simp [args])
    (kind_source (Loader.kindAt spec_LUISSD kinds 3 (by simp) _ rfl x (by simp [args]))))
  obtain ⟨sy, hy⟩ := Option.isSome_iff_exists.mp (o.source y (by simp [args])
    (kind_source (Loader.kindAt spec_LUISSD kinds 4 (by simp) _ rfl y (by simp [args]))))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_LUISSD kinds 5 (by simp) _ rfl dst (by simp [args]))))
  have code : m.code = d.code := by rw [hm]; rfl
  obtain ⟨e, found, count⟩ := validated_gc_bif_arity (decode_module_validated hd) (by rw [← code]; exact mem)
    (by simp [op]) (i := index) (by simp [args]) below
  have arity : e.arity.val = 2 := by
    rw [args] at count
    simp at count
    omega
  obtain ⟨row, lowered⟩ := Option.isSome_iff_exists.mp (lower_bif_isSome hm atomsIn narrow hctx found
    (args := [x, y]) (srcs := [sx, sy]) (by simp [arity]) (by simp [hx, hy]) hr (fail := ft))
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, hft, lowered]

/-- `gc_bif3` 152, whose fail operand is a label (`0` or non-zero). -/
theorem proj_gcBif3 : ProjOk ⟨152, labelFailShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 152 := op
  obtain ⟨l, shape⟩ := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 152#u32) (by rw [op]; rfl) opInfo_152
  obtain ⟨fail, live, index, x, y, z, dst, args⟩ := Loader.len7 (by simpa using len)
  obtain rfl : fail = .Label l := by simpa [args] using shape
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨live, rfl⟩ := kind_unsigned (Loader.kindAt spec_LUISSSD kinds 1 (by simp) _ rfl live (by simp [args]))
  obtain ⟨index, rfl, below⟩ := kind_import_below
    (Loader.kindAt spec_LUISSSD kinds 2 (by simp) _ rfl index (by simp [args]))
  obtain ⟨sx, hx⟩ := Option.isSome_iff_exists.mp (o.source x (by simp [args])
    (kind_source (Loader.kindAt spec_LUISSSD kinds 3 (by simp) _ rfl x (by simp [args]))))
  obtain ⟨sy, hy⟩ := Option.isSome_iff_exists.mp (o.source y (by simp [args])
    (kind_source (Loader.kindAt spec_LUISSSD kinds 4 (by simp) _ rfl y (by simp [args]))))
  obtain ⟨sz, hz⟩ := Option.isSome_iff_exists.mp (o.source z (by simp [args])
    (kind_source (Loader.kindAt spec_LUISSSD kinds 5 (by simp) _ rfl z (by simp [args]))))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_LUISSSD kinds 6 (by simp) _ rfl dst (by simp [args]))))
  have code : m.code = d.code := by rw [hm]; rfl
  obtain ⟨e, found, count⟩ := validated_gc_bif_arity (decode_module_validated hd) (by rw [← code]; exact mem)
    (by simp [op]) (i := index) (by simp [args]) below
  have arity : e.arity.val = 3 := by
    rw [args] at count
    simp at count
    omega
  obtain ⟨row, lowered⟩ := Option.isSome_iff_exists.mp (lower_bif_isSome hm atomsIn narrow hctx found
    (args := [x, y, z]) (srcs := [sx, sy, sz]) (by simp [arity]) (by simp [hx, hy, hz]) hr (fail := ft))
  apply Loader.lowerSource_of_lowerInstruction
  simp [lowerInstruction, op, args, lowerSingle, hft, lowered]

/-! ### `move`, `make_fun3`, the switches and `is_map` -/

set_option maxRecDepth 4096 in
theorem opInfo_156 : beam.opcodes.op_info 156#u32 = ok (some
    { «name» := toStr "is_map", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 156#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_171 : beam.opcodes.op_info 171#u32 = ok (some
    { «name» := toStr "make_fun3", arity := 3#u8, spec := toStr "TDl", obsolete := false }) := by
  apply lookupOp _ 171#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_TDl : (toStr "TDl").val = [84#u8, 68#u8, 108#u8] := by
  decide +kernel

/-- `move` 64 `Src Dst`. -/
theorem proj_moveWide : ProjOk ⟨64, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 64 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 64#u32) (by rw [op]; rfl) opInfo_64
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args])
    (kind_source (Loader.kindAt spec_SD kinds 0 (by simp) _ rfl a (by simp [args]))))
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest b (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_SD kinds 1 (by simp) _ rfl b (by simp [args]))))
  exact Loader.lowerSource_of_lowerInstruction (by simp [lowerInstruction, op, args, lowerSingle, hx, hz])

/-- `make_fun3` 171 `Index Dst [Free...]`: the check gives the FunT entry and its count of free
variables (`TablesNarrow.makeFunFits`). -/
theorem proj_makeFunWide : ProjOk ⟨171, makeFunWideShape⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc _
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx mem
  replace op : ins.opcode.val = 171 := op
  obtain ⟨index, dst, l, args, free⟩ : makeFunWideShape ins := shape
  obtain ⟨_, kinds⟩ := o.entry (X := 171#u32) (by rw [op]; rfl) opInfo_171
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args])
    (Loader.kind_dest (Loader.kindAt spec_TDl kinds 1 (by simp) _ rfl dst (by simp [args]))))
  obtain ⟨vs, hvs⟩ := mapM_some (f := ctx.src) (l := l.val) fun a am =>
    o.item l (by simp [args]) a am (free a am)
  obtain ⟨fe, hfe, count⟩ := narrow.makeFunFits ins mem op index dst l args
  obtain ⟨_, hmod, _, _⟩ := Loader.context_eq hctx
  have entry : ctx.module.funs.val[index.val]? = some fe := by rw [hmod]; exact hfe
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, entry, count, hvs, hz])

/-- `select_val` 59 and `select_tuple_arity` 60 on any register: the extended front end lowers them
(`LiftGuard.decodeSelect`). -/
theorem proj_selectWide {n : Nat} (which : n = 59 ∨ n = 60) : ProjOk ⟨n, selectWideShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = n := op
  obtain ⟨a, f, items, args, reg, nz, _, _, pairs⟩ : selectWideShape ins := shape
  have src : IsSource a := by cases a <;> first | trivial | exact reg.elim
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) src)
  obtain ⟨tf, htf⟩ := Option.isSome_iff_exists.mp (o.label f (by simp [args]) nz)
  have keyOk : ∀ x, LiftAdmit.F0SwitchKey x → x ∈ items.val → (ctx.src x).isSome := by
    intro x key member
    cases x
    case Unsigned n =>
      have small : n.val < 9223372036854775808 := by have : n.val < 2 ^ 59 := key; omega
      simp [Context.src, source, register, immediate]
      exact small
    all_goals first
      | exact key.elim
      | exact o.item items (by simp [args]) _ member trivial
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (selectCases_isSome ctx items.val
    (fun k hk e => keyOk _ ((pairs k hk).1 e) (List.getElem_mem hk))
    (fun k hk e => by
      obtain ⟨l, hl, lnz⟩ := (pairs k hk).2 e
      have member := List.getElem_mem hk
      rw [hl] at member ⊢
      exact o.itemLabel items (by simp [args]) l member lnz))
  cases hl0 : lowerInstruction ctx pc ins with
  | some _ => simp [LiftGuard.lowerSource, hl0]
  | none =>
    have guard : LiftGuard.decodeTypeGuard ctx ins = none := by
      rcases which with rfl | rfl <;> simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op]
    have data : LiftGuard.decodeData ctx ins = none := by
      rcases which with rfl | rfl <;> simp [LiftGuard.decodeData, op]
    rcases which with rfl | rfl <;>
      simp [LiftGuard.lowerSource, hl0, guard, data, LiftGuard.decodeSelect, op, args, hv, hcs, htf]

/-- `is_map` 156 `Fail Src`: the reference front end reads it as `hasMapFields` of no keys
(`lowerStructured`), which needs a real label. -/
theorem proj_isMap : ProjOk ⟨156, failShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 156 := op
  replace shape : failShape ins := shape
  obtain ⟨l, s, args, src⟩ := o.ls (X := 156#u32) (by rw [op]; rfl) opInfo_156
  have nz := shape l (by simp [args])
  obtain ⟨t, ht⟩ := failTarget_of nz (o.label l (by simp [args]) nz)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source s (by simp [args]) src)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured, ht, hx])

/-! ### Maps -/

set_option maxRecDepth 4096 in
theorem opInfo_154 : beam.opcodes.op_info 154#u32 = ok (some
    { «name» := toStr "put_map_assoc", arity := 5#u8, spec := toStr "LSDUl", obsolete := false }) := by
  apply lookupOp _ 154#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_155 : beam.opcodes.op_info 155#u32 = ok (some
    { «name» := toStr "put_map_exact", arity := 5#u8, spec := toStr "LSDUl", obsolete := false }) := by
  apply lookupOp _ 155#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_157 : beam.opcodes.op_info 157#u32 = ok (some
    { «name» := toStr "has_map_fields", arity := 3#u8, spec := toStr "LSl", obsolete := false }) := by
  apply lookupOp _ 157#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_158 : beam.opcodes.op_info 158#u32 = ok (some
    { «name» := toStr "get_map_elements", arity := 3#u8, spec := toStr "LSl", obsolete := false }) := by
  apply lookupOp _ 158#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_181 : beam.opcodes.op_info 181#u32 = ok (some
    { «name» := toStr "update_record", arity := 5#u8, spec := toStr "AUSDl", obsolete := false }) := by
  apply lookupOp _ 181#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

/-! ### `try` (104), `try_end` (105), `try_case` (106), `try_case_end` (107), `raise` (108) -/

set_option maxRecDepth 4096 in
theorem opInfo_104 : beam.opcodes.op_info 104#u32 = ok (some
    { «name» := toStr "try", arity := 2#u8, spec := toStr "YL", obsolete := false }) := by
  apply lookupOp _ 104#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_105 : beam.opcodes.op_info 105#u32 = ok (some
    { «name» := toStr "try_end", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 105#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_106 : beam.opcodes.op_info 106#u32 = ok (some
    { «name» := toStr "try_case", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 106#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_107 : beam.opcodes.op_info 107#u32 = ok (some
    { «name» := toStr "try_case_end", arity := 1#u8, spec := toStr "S", obsolete := false }) := by
  apply lookupOp _ 107#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_108 : beam.opcodes.op_info 108#u32 = ok (some
    { «name» := toStr "raise", arity := 2#u8, spec := toStr "SS", obsolete := false }) := by
  apply lookupOp _ 108#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

private theorem spec_AUSDl : (toStr "AUSDl").val = [65#u8, 85#u8, 83#u8, 68#u8, 108#u8] := by
  first | rfl | decide +kernel

theorem spec_LSDUl : (toStr "LSDUl").val = [76#u8, 83#u8, 68#u8, 85#u8, 108#u8] := by
  decide +kernel

/-- An even operand list splits into pairs, the entries at even places first. -/
private theorem pairs_some {α : Type} {P Q : α → Prop} : ∀ {l : List α}, l.length % 2 = 0 →
    (∀ (k : Nat) (hk : k < l.length), (k % 2 = 0 → P l[k]) ∧ (k % 2 = 1 → Q l[k])) →
    ∃ ps, pairs l = some ps ∧ ∀ p ∈ ps, P p.1 ∧ Q p.2
  | [], _, _ => ⟨[], rfl, by simp⟩
  | [_], even, _ => by simp at even
  | a :: b :: rest, even, all => by
    obtain ⟨ps, run, each⟩ := pairs_some (P := P) (Q := Q) (l := rest)
      (by simp only [List.length_cons] at even; omega)
      (fun k hk => by
        have h := all (k + 2) (by simp only [List.length_cons]; omega)
        exact ⟨fun e => by simpa using h.1 (by omega), fun e => by simpa using h.2 (by omega)⟩)
    have first := (all 0 (by simp)).1 rfl
    have second := (all 1 (by simp)).2 rfl
    refine ⟨(a, b) :: ps, by simp [pairs, run], fun p mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨first, second⟩
    · exact each p later

/-- `put_map_assoc` 154 and `put_map_exact` 155 `Fail Src Dst Live [Key, Value...]` with fail label 0. -/
theorem proj_putMap {n : Nat} (which : n = 154 ∨ n = 155) : ProjOk ⟨n, putMapShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = n := op
  obtain ⟨src, dst, live, l, args, even, _, free⟩ : putMapShape ins := shape
  have kinds : Loader.Kinds d ins (toStr "LSDUl") := by
    rcases which with rfl | rfl
    · exact (o.entry (X := 154#u32) (by rw [op]; rfl) opInfo_154).2
    · exact (o.entry (X := 155#u32) (by rw [op]; rfl) opInfo_155).2
  have ks := kind_source (Loader.kindAt spec_LSDUl kinds 1 (by simp) _ rfl src (by simp [args]))
  have kd := Loader.kind_dest (Loader.kindAt spec_LSDUl kinds 2 (by simp) _ rfl dst (by simp [args]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_LSDUl kinds 3 (by simp) _ rfl live (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source src (by simp [args]) ks)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args]) kd)
  obtain ⟨vs, hvs⟩ := mapM_some (f := ctx.src) (l := l.val) fun a am =>
    o.item l (by simp [args]) a am (free a am)
  obtain ⟨ps, hps, _⟩ := pairs_some (P := fun _ => True) (Q := fun _ => True) even
    (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
  have hf : ctx.failTarget (.Label 0#u32) = some none := by simp [Context.failTarget]
  apply Loader.lowerSource_of_lowerInstruction
  rcases which with rfl | rfl <;>
    simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
      hps, hx, hvs, hz, hf]

/-- `has_map_fields` 157 `Fail Src [Key...]` with a real fail label. -/
theorem proj_mapFields : ProjOk ⟨157, mapKeysShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 157 := op
  obtain ⟨f, src, l, args, nz, _, _, free⟩ : mapKeysShape ins := shape
  obtain ⟨_, kinds⟩ := o.entry (X := 157#u32) (by rw [op]; rfl) opInfo_157
  have ks := kind_source (Loader.kindAt Loader.spec_LSl kinds 1 (by simp) _ rfl src (by simp [args]))
  obtain ⟨t, ht⟩ := failTarget_of nz (o.label f (by simp [args]) nz)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source src (by simp [args]) ks)
  obtain ⟨vs, hvs⟩ := mapM_some (f := ctx.src) (l := l.val) fun a am =>
    o.item l (by simp [args]) a am (free a am)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured, ht, hx, hvs])

/-- `get_map_elements` 158 `Fail Src [Key, Dst...]` with a real fail label. -/
theorem proj_getMap : ProjOk ⟨158, getMapShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 158 := op
  obtain ⟨f, src, l, args, nz, even, _, each⟩ : getMapShape ins := shape
  obtain ⟨_, kinds⟩ := o.entry (X := 158#u32) (by rw [op]; rfl) opInfo_158
  have ks := kind_source (Loader.kindAt Loader.spec_LSl kinds 1 (by simp) _ rfl src (by simp [args]))
  obtain ⟨t, ht⟩ := failTarget_of nz (o.label f (by simp [args]) nz)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source src (by simp [args]) ks)
  have inside : BeamArg.List l ∈ ins.args.val := by simp [args]
  obtain ⟨ps, hps, ok⟩ := pairs_some (P := fun a => (ctx.src a).isSome) (Q := fun a => (register a).isSome) even
    (fun k hk => ⟨fun e => o.item l inside _ (List.getElem_mem hk) ((each k hk).1 e),
      fun e => o.itemDest l inside _ (List.getElem_mem hk) ((each k hk).2 e)⟩)
  obtain ⟨vs, hvs⟩ := mapM_some (f := ctx.src ∘ Prod.fst) (l := ps) fun p pm => (ok p pm).1
  obtain ⟨ds, hds⟩ := mapM_some (f := register ∘ Prod.snd) (l := ps) fun p pm => (ok p pm).2
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
      hps, ht, hx, hvs, hds])

/-- `update_record` 181 `Hint Size Src Dst [Pos, Val...]` with `1 ≤ Pos ≤ Size`. -/
theorem proj_updateRecord : ProjOk ⟨181, updateRecordShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 181 := op
  obtain ⟨hint, size, src, dst, l, args, _, srcOk, even, _, each⟩ : updateRecordShape ins := shape
  obtain ⟨_, kinds⟩ := o.entry (X := 181#u32) (by rw [op]; rfl) opInfo_181
  have kd := Loader.kind_dest (Loader.kindAt spec_AUSDl kinds 3 (by simp) _ rfl dst (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source src (by simp [args]) srcOk)
  obtain ⟨dr, hdr⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args]) kd)
  have inside : BeamArg.List l ∈ ins.args.val := by simp [args]
  obtain ⟨ps, hps, ok⟩ := pairs_some
    (P := fun a => ∃ v : U64, a = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val)
    (Q := fun a => (ctx.src a).isSome) even
    (fun k hk => ⟨fun e => (each k hk).1 e,
      fun e => o.item l inside _ (List.getElem_mem hk) ((each k hk).2 e)⟩)
  obtain ⟨idxs, hidxs⟩ := mapM_some
    (f := fun p : BeamArg × BeamArg =>
      match p.1 with
      | .Unsigned u => if 0 < u.val ∧ u.val ≤ size.val then some (u.val - 1) else none
      | _ => none)
    (l := ps) fun p pm => by
      obtain ⟨u, hu, pos, le⟩ := (ok p pm).1
      simp [hu, pos, le]
  obtain ⟨vs, hvs⟩ := mapM_some (f := ctx.src ∘ Prod.snd) (l := ps) fun p pm => (ok p pm).2
  refine Loader.lowerSource_of_lowerInstruction ?_
  simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
    lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, hps, hx, hvs, hdr]
  cases hm' : List.mapM (m := Option) _ ps with
  | some _ => rfl
  | none =>
    exfalso
    have hnone : List.mapM (fun p : BeamArg × BeamArg =>
        match p.1 with
        | .Unsigned u => if 0 < u.val ∧ u.val ≤ size.val then some (u.val - 1) else none
        | _ => none) ps = none :=
      Eq.trans (congrArg (fun f => List.mapM (m := Option) f ps)
        (funext fun p => by cases p.1 <;> first | rfl | (dsimp only; split_ifs <;> rfl))) hm'
    rw [hidxs] at hnone
    cases hnone
theorem spec_YL : (toStr "YL").val = [89#u8, 76#u8] := by
  decide +kernel

theorem spec_Y : (toStr "Y").val = [89#u8] := by
  decide +kernel

theorem spec_SS : (toStr "SS").val = [83#u8, 83#u8] := by
  decide +kernel

private theorem label_required_try : beam.validate.label_required 104#u16 = ok true := by
  unfold beam.validate.label_required
  simp only [beam.opcodes.OP_CALL, beam.opcodes.OP_CALL_LAST, beam.opcodes.OP_CALL_ONLY,
    beam.opcodes.OP_JUMP, beam.opcodes.OP_LOOP_REC_END, beam.opcodes.OP_WAIT,
    beam.opcodes.OP_WAIT_TIMEOUT, beam.opcodes.OP_CATCH, beam.opcodes.OP_TRY]
  iterate 8 rw [if_neg (by decide)]
  exact if_pos (by decide)

private theorem kind_label_try {m : BeamModule} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m 104#u16 76#u8 a = ok true) : ∃ l : U32, a = .Label l ∧ l.val ≠ 0 := by
  obtain ⟨l, rfl⟩ := kind_label h
  refine ⟨l, rfl, fun zero => ?_⟩
  have hl : l = 0#u32 := UScalar.eq_of_val_eq (by simp [zero])
  subst hl
  change (if (0#u32 != 0#u32) = true then ok true else do
      let b ← beam.validate.label_required 104#u16
      ok (¬ b)) = ok true at h
  rw [show (0#u32 != 0#u32) = false from by decide, label_required_try] at h
  simp at h

private theorem kind_y {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 89#u8 a = ok true) :
    (∃ r, a = .YReg r) ∨ ∃ r t, a = .TypedReg r true t := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  case YReg r => exact .inl ⟨r, rfl⟩
  case TypedReg r isY t =>
    cases isY
    · have hf : false = true := Result.ok_injective h; cases hf
    · exact .inr ⟨r, t, rfl⟩
  all_goals exfalso; have hf : false = true := Result.ok_injective h; cases hf

private theorem reg_of_kind_y {link : Linkage} {m d : BeamModule} {bytes : Slice U8}
    {lits : List (Option FullVal)} {ctx : Context} {ins : BeamInstr} {a : BeamArg}
    (o : Operands ctx d ins) (mem : a ∈ ins.args.val)
    (hy : (∃ r, a = .YReg r) ∨ ∃ r t, a = .TypedReg r true t) :
    ∃ slot, register a = some slot := by
  have src : IsSource a := by rcases hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (o.source a mem src)
  rcases hy with ⟨r, rfl⟩ | ⟨r, t, rfl⟩ <;>
    simp [Context.src, source, register, immediate] at hv <;> exact ⟨1024 + r.val, by simp [register, hv.1]⟩

/-- `try` 104 `Y L`. -/
theorem proj_try : ProjOk ⟨104, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 104 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 104#u32) (by rw [op]; rfl) opInfo_104
  obtain ⟨y, lArg, args⟩ := Loader.len2 (by simpa using len)
  have hy := kind_y (Loader.kindAt spec_YL kinds 0 (by simp) _ rfl y (by simp [args]))
  have hl := Loader.kindAt spec_YL kinds 1 (by simp) _ rfl lArg (by simp [args])
  rw [show ins.opcode = 104#u16 from UScalar.eq_of_val_eq op] at hl
  obtain ⟨l, rfl, nz⟩ := kind_label_try hl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (o.label l (by simp [args]) nz)
  obtain ⟨slot, hslot⟩ := reg_of_kind_y (link := link) (m := m) (bytes := bytes) (lits := lits) o (by simp [args]) hy
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hslot, ht])

/-- `try_end` 105 `Y`. -/
theorem proj_tryEnd : ProjOk ⟨105, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 105 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 105#u32) (by rw [op]; rfl) opInfo_105
  obtain ⟨y, args⟩ := Loader.len1 (by simpa using len)
  have hy := kind_y (Loader.kindAt spec_Y kinds 0 (by simp) _ rfl y (by simp [args]))
  obtain ⟨slot, hslot⟩ := reg_of_kind_y (link := link) (m := m) (bytes := bytes) (lits := lits) o (by simp [args]) hy
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hslot])

/-- `try_case` 106 `Y`. -/
theorem proj_tryCase : ProjOk ⟨106, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 106 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 106#u32) (by rw [op]; rfl) opInfo_106
  obtain ⟨y, args⟩ := Loader.len1 (by simpa using len)
  have hy := kind_y (Loader.kindAt spec_Y kinds 0 (by simp) _ rfl y (by simp [args]))
  obtain ⟨slot, hslot⟩ := reg_of_kind_y (link := link) (m := m) (bytes := bytes) (lits := lits) o (by simp [args]) hy
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hslot])

/-- `try_case_end` 107 `S`. -/
theorem proj_tryCaseEnd : ProjOk ⟨107, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 107 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 107#u32) (by rw [op]; rfl) opInfo_107
  obtain ⟨a, args⟩ := Loader.len1 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_S kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hx])

/-- `raise` 108 `S S`. -/
theorem proj_raise : ProjOk ⟨108, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 108 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 108#u32) (by rw [op]; rfl) opInfo_108
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_SS kinds 0 (by simp) _ rfl a (by simp [args]))
  have sb := kind_source (Loader.kindAt spec_SS kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.source b (by simp [args]) sb)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hx, hy])

set_option maxRecDepth 4096 in
theorem opInfo_21 : beam.opcodes.op_info 21#u32 = ok (some
    { «name» := toStr "remove_message", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOp _ 21#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_23 : beam.opcodes.op_info 23#u32 = ok (some
    { «name» := toStr "loop_rec", arity := 2#u8, spec := toStr "LD", obsolete := false }) := by
  apply lookupOp _ 23#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_24 : beam.opcodes.op_info 24#u32 = ok (some
    { «name» := toStr "loop_rec_end", arity := 1#u8, spec := toStr "L", obsolete := false }) := by
  apply lookupOp _ 24#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_25 : beam.opcodes.op_info 25#u32 = ok (some
    { «name» := toStr "wait", arity := 1#u8, spec := toStr "L", obsolete := false }) := by
  apply lookupOp _ 25#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_26 : beam.opcodes.op_info 26#u32 = ok (some
    { «name» := toStr "wait_timeout", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 26#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_173 : beam.opcodes.op_info 173#u32 = ok (some
    { «name» := toStr "recv_marker_bind", arity := 2#u8, spec := toStr "SS", obsolete := false }) := by
  apply lookupOp _ 173#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_174 : beam.opcodes.op_info 174#u32 = ok (some
    { «name» := toStr "recv_marker_clear", arity := 1#u8, spec := toStr "S", obsolete := false }) := by
  apply lookupOp _ 174#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_175 : beam.opcodes.op_info 175#u32 = ok (some
    { «name» := toStr "recv_marker_reserve", arity := 1#u8, spec := toStr "D", obsolete := false }) := by
  apply lookupOp _ 175#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_176 : beam.opcodes.op_info 176#u32 = ok (some
    { «name» := toStr "recv_marker_use", arity := 1#u8, spec := toStr "S", obsolete := false }) := by
  apply lookupOp _ 176#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

private theorem spec_LD : (toStr "LD").val = [76#u8, 68#u8] := by
  decide +kernel

private theorem spec_D : (toStr "D").val = [68#u8] := by
  decide +kernel

/-- `remove_message` 21. -/
theorem proj_removeMessage : ProjOk ⟨21, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvEmptyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have args : ins.args.val = [] := shape
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle])

/-- `timeout` 22. -/
theorem proj_timeout : ProjOk ⟨22, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvEmptyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have args : ins.args.val = [] := shape
  exact Loader.lowerSource_of_lowerInstruction
    (by
      have h : lowerSingle ctx pc 22 [] = some (.exec .recvTimeout [] []) := by
        simp [lowerSingle, lowerComparison, lowerBits, lowerStructured,
          lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes]
      simp [lowerInstruction, op, args, h])

/-- `loop_rec` 23 `L D`. -/
theorem proj_loopRec : ProjOk ⟨23, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvLabel2Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 23 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 23#u32) (by rw [op]; rfl) opInfo_23
  obtain ⟨l, dst, args, lne⟩ := shape
  have lnz : l.val ≠ 0 := fun z => lne (UScalar.eq_of_val_eq (by simpa using z))
  have kd := Loader.kind_dest (Loader.kindAt spec_LD kinds 1 (by simp) _ rfl dst (by simp [args]))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (o.label l (by simp [args]) lnz)
  obtain ⟨reg, hreg⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args]) kd)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, ht, hreg])

/-- `loop_rec_end` 24 `L`. -/
theorem proj_loopRecEnd : ProjOk ⟨24, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvLabel1Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 24 := op
  obtain ⟨l, args, lne⟩ := shape
  have lnz : l.val ≠ 0 := fun z => lne (UScalar.eq_of_val_eq (by simpa using z))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (o.label l (by simp [args]) lnz)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, ht])

/-- `wait` 25 `L`. -/
theorem proj_wait : ProjOk ⟨25, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvLabel1Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 25 := op
  obtain ⟨l, args, lne⟩ := shape
  have lnz : l.val ≠ 0 := fun z => lne (UScalar.eq_of_val_eq (by simpa using z))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (o.label l (by simp [args]) lnz)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, ht])

/-- `wait_timeout` 26 `L S`. -/
theorem proj_waitTimeout : ProjOk ⟨26, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvLabel2Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 26 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 26#u32) (by rw [op]; rfl) opInfo_26
  obtain ⟨l, dur, args, lne⟩ := shape
  have lnz : l.val ≠ 0 := fun z => lne (UScalar.eq_of_val_eq (by simpa using z))
  have sd := kind_source (Loader.kindAt spec_LS kinds 1 (by simp) _ rfl dur (by simp [args]))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (o.label l (by simp [args]) lnz)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source dur (by simp [args]) sd)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, ht, hx])

/-- `recv_marker_bind` 173 `S S`. -/
theorem proj_recvMarkerBind : ProjOk ⟨173, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvArg2Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 173 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 173#u32) (by rw [op]; rfl) opInfo_173
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_SS kinds 0 (by simp) _ rfl a (by simp [args]))
  have sb := kind_source (Loader.kindAt spec_SS kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.source b (by simp [args]) sb)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hx, hy])

/-- `recv_marker_clear` 174 `S`. -/
theorem proj_recvMarkerClear : ProjOk ⟨174, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvArg1Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 174 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 174#u32) (by rw [op]; rfl) opInfo_174
  obtain ⟨a, args⟩ := Loader.len1 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_S kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hx])

/-- `recv_marker_reserve` 175 `D`. -/
theorem proj_recvMarkerReserve : ProjOk ⟨175, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvArg1Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 175 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 175#u32) (by rw [op]; rfl) opInfo_175
  obtain ⟨dst, args⟩ := Loader.len1 (by simpa using len)
  have kd := Loader.kind_dest (Loader.kindAt spec_D kinds 0 (by simp) _ rfl dst (by simp [args]))
  obtain ⟨reg, hreg⟩ := Option.isSome_iff_exists.mp (o.dest dst (by simp [args]) kd)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hreg])

/-- `recv_marker_use` 176 `S`. -/
theorem proj_recvMarkerUse : ProjOk ⟨176, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvArg1Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 176 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 176#u32) (by rw [op]; rfl) opInfo_176
  obtain ⟨a, args⟩ := Loader.len1 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_S kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, hx])

/-! ### The certified build -/

private theorem spec_SDU : (toStr "SDU").val = [83#u8, 68#u8, 85#u8] := by
  decide +kernel

private theorem spec_LSUD : (toStr "LSUD").val = [76#u8, 83#u8, 85#u8, 68#u8] := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem opInfo_165 : beam.opcodes.op_info 165#u32 = ok (some
    { «name» := toStr "bs_get_tail", arity := 3#u8, spec := toStr "SDU", obsolete := false }) := by
  apply lookupOp _ 165#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_166 : beam.opcodes.op_info 166#u32 = ok (some
    { «name» := toStr "bs_start_match3", arity := 4#u8, spec := toStr "LSUD", obsolete := false }) := by
  apply lookupOp _ 166#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_167 : beam.opcodes.op_info 167#u32 = ok (some
    { «name» := toStr "bs_get_position", arity := 3#u8, spec := toStr "SDU", obsolete := false }) := by
  apply lookupOp _ 167#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_168 : beam.opcodes.op_info 168#u32 = ok (some
    { «name» := toStr "bs_set_position", arity := 2#u8, spec := toStr "SS", obsolete := false }) := by
  apply lookupOp _ 168#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

/-- `bs_init_writable` 133 (no operands). -/
theorem proj_bsInitWritable : ProjOk ⟨133, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvEmptyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have args : ins.args.val = [] := shape
  exact Loader.lowerSource_of_lowerInstruction
    (by
      have h : lowerSingle ctx pc 133 [] = some (.exec .move [.lit (.bitstring ⟨[]⟩)] [0]) := by
        simp [lowerSingle, lowerComparison, lowerBits, lowerStructured,
          lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes]
      simp [lowerInstruction, op, args, h])

/-- `raw_raise` 161 (no operands). -/
theorem proj_rawRaise : ProjOk ⟨161, BeamcProofs.Sim.BeamToSsa.LiftAdmit.recvEmptyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have args : ins.args.val = [] := shape
  exact Loader.lowerSource_of_lowerInstruction
    (by
      have h : lowerSingle ctx pc 161 [] = some (.exec .rawRaise [.reg 0, .reg 1, .reg 2] [0]) := by
        simp [lowerSingle, lowerComparison, lowerBits, lowerStructured,
          lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes]
      simp [lowerInstruction, op, args, h])

/-- `bs_get_tail` 165 `SDU`. -/
theorem proj_bsGetTail : ProjOk ⟨165, BeamcProofs.Sim.BeamToSsa.LiftAdmit.bsMatchArg3Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 165 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 165#u32) (by rw [op]; rfl) opInfo_165
  obtain ⟨a, b, c, args⟩ := Loader.len3 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_SDU kinds 0 (by simp) _ rfl a (by simp [args]))
  have kb := Loader.kind_dest (Loader.kindAt spec_SDU kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_SDU kinds 2 (by simp) _ rfl c (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.dest b (by simp [args]) kb)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, hx, hy])

/-- `bs_start_match3` 166 `LSUD`. -/
theorem proj_bsStartMatch3 : ProjOk ⟨166, BeamcProofs.Sim.BeamToSsa.LiftAdmit.bsMatchArg4Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 166 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 166#u32) (by rw [op]; rfl) opInfo_166
  obtain ⟨a, b, c, e, args⟩ := Loader.len4 (by simpa using len)
  obtain ⟨l, rfl⟩ := kind_label (Loader.kindAt spec_LSUD kinds 0 (by simp) _ rfl a (by simp [args]))
  have sb := kind_source (Loader.kindAt spec_LSUD kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_LSUD kinds 2 (by simp) _ rfl c (by simp [args]))
  have ke := Loader.kind_dest (Loader.kindAt spec_LSUD kinds 3 (by simp) _ rfl e (by simp [args]))
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp (failTarget_label_isSome (fun nz => o.label l (by simp [args]) nz))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source b (by simp [args]) sb)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.dest e (by simp [args]) ke)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, hft, hx, hy])

/-- `bs_get_position` 167 `SDU`. -/
theorem proj_bsGetPosition : ProjOk ⟨167, BeamcProofs.Sim.BeamToSsa.LiftAdmit.bsMatchArg3Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 167 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 167#u32) (by rw [op]; rfl) opInfo_167
  obtain ⟨a, b, c, args⟩ := Loader.len3 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_SDU kinds 0 (by simp) _ rfl a (by simp [args]))
  have kb := Loader.kind_dest (Loader.kindAt spec_SDU kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_SDU kinds 2 (by simp) _ rfl c (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.dest b (by simp [args]) kb)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, hx, hy])

/-- `bs_set_position` 168 `SS`. -/
theorem proj_bsSetPosition : ProjOk ⟨168, BeamcProofs.Sim.BeamToSsa.LiftAdmit.bsMatchArg2Shape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = 168 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 168#u32) (by rw [op]; rfl) opInfo_168
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  have sa := kind_source (Loader.kindAt spec_SS kinds 0 (by simp) _ rfl a (by simp [args]))
  have sb := kind_source (Loader.kindAt spec_SS kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) sa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.source b (by simp [args]) sb)
  exact Loader.lowerSource_of_lowerInstruction
    (by simp [lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, hx, hy])

/-- **The projection of every opcode of `wideOps` except `bs_create_bin` (177)** (which
`check_fragment` decides via `Fragment.InFragment.createBin`), the float opcodes `96..102`
(`Fragment.InFragment.floats`, `FragmentShapes.float_lowers`), `bs_start_match4` (170,
`Fragment.InFragment.startMatch`), and `bs_match` (182, `Fragment.InFragment.bsMatch`). -/
theorem projects_wide : ∀ n ∈ wideOpcodes, n ≠ 177 → n ∉ Fragment.floatOps →
    n ∉ Fragment.startMatchOps → n ∉ Fragment.bsMatchOps → ProjOk ⟨n, wideShape n⟩ := by
  intro n mem ne177 notFloat notStart notBsm
  simp only [wideOpcodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_guard (.inl rfl)
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_guard (.inr (.inl rfl))
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_guard (.inr (.inr (.inl rfl)))
  · exact proj_guard (.inr (.inr (.inr rfl)))
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_bsInitWritable
  · exact proj_rawRaise
  · exact proj_testArity
  · exact proj_isTaggedTuple
  · exact proj_getList
  · exact proj_getTupleElement
  · exact proj_putList
  · exact proj_getHdTl (.inl rfl)
  · exact proj_getHdTl (.inr rfl)
  · exact proj_putTuple2
  iterate 6 exact proj_compare (by simp)
  · exact proj_trim
  · exact proj_tagged (.inl rfl)
  · exact proj_ifEnd
  · exact proj_tagged (.inr (.inl rfl))
  · exact proj_tagged (.inr (.inr rfl))
  · exact proj_bif0
  · exact proj_bif1
  · exact proj_bif2
  · exact proj_bif3
  · exact proj_gcBif1
  · exact proj_gcBif2
  · exact proj_gcBif3
  · exact proj_callExt
  · exact proj_callExtLast
  · exact proj_swapWide
  · exact proj_moveWide
  · exact proj_makeFunWide
  · exact proj_selectWide (.inl rfl)
  · exact proj_selectWide (.inr rfl)
  · exact proj_isMap
  · exact proj_apply
  · exact proj_applyLast
  · exact proj_putMap (.inl rfl)
  · exact proj_putMap (.inr rfl)
  · exact proj_mapFields
  · exact proj_getMap
  · exact proj_bsGetTail
  · exact proj_bsStartMatch3
  · exact proj_bsGetPosition
  · exact proj_bsSetPosition
  · exact absurd (by simp [Fragment.startMatchOps]) notStart
  · exact absurd rfl ne177
  · exact proj_updateRecord
  · exact absurd (by simp [Fragment.bsMatchOps]) notBsm
  · exact proj_send
  · exact proj_removeMessage
  · exact proj_timeout
  · exact proj_loopRec
  · exact proj_loopRecEnd
  · exact proj_wait
  · exact proj_waitTimeout
  · exact proj_recvMarkerBind
  · exact proj_recvMarkerClear
  · exact proj_recvMarkerReserve
  · exact proj_recvMarkerUse
  iterate 7 exact absurd (by simp [Fragment.floatOps]) notFloat
  · exact proj_try
  · exact proj_tryEnd
  · exact proj_tryCase
  · exact proj_tryCaseEnd
  · exact proj_raise
  · exact proj_isFunction2

/-- Every instruction the certified build accepts other than `bs_create_bin` (177), float ops,
`bs_start_match4` (170), and `bs_match` (182) has a proved projection. -/
theorem projects_certified {ins : BeamInstr} (ne177 : ins.opcode.val ≠ 177)
    (notFloat : ins.opcode.val ∉ Fragment.floatOps)
    (notStart : ins.opcode.val ∉ Fragment.startMatchOps)
    (notBsm : ins.opcode.val ∉ Fragment.bsMatchOps)
    (h : Certified ins) : Projects ins := by
  rcases h with ⟨spec, mem, op, shape, _⟩ | ⟨mem, shape⟩
  · exact ⟨spec, projects_all spec mem, op, shape⟩
  · exact ⟨⟨ins.opcode.val, wideShape ins.opcode.val⟩, projects_wide _ (wide_val mem) ne177 notFloat notStart notBsm, rfl, shape⟩

/-- **Every instruction of a certified module lowers** under the source front end, so every
opcode group of `Fragment.InFragment` does. -/
theorem CompileSpec.groupLowers {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    {link : Linkage} (linked : link.names = st.core.atom_table.val)
    (litsTotal : ∀ k m, st.beam.modules.val[k]? = some m → ∀ i, i < m.literals.val.length →
      ∃ v, (moduleLiterals link st.beam.modules.val k)[i]? = some (some v))
    {i : Nat} {m : BeamModule} (hm : st.beam.modules.val[i]? = some m) (ops : List Nat)
    (no177 : 177 ∉ ops) (noFloat : ∀ op ∈ ops, op ∉ Fragment.floatOps)
    (noStart : ∀ op ∈ ops, op ∉ Fragment.startMatchOps)
    (noBsm : ∀ op ∈ ops, op ∉ Fragment.bsMatchOps) :
    Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i) ops := by
  intro ctx hctx index ins insAt opMem pc hpc
  have ne177 : ins.opcode.val ≠ 177 := fun h => no177 (h ▸ opMem)
  have notFloat : ins.opcode.val ∉ Fragment.floatOps := noFloat _ opMem
  have notStart : ins.opcode.val ∉ Fragment.startMatchOps := noStart _ opMem
  have notBsm : ins.opcode.val ∉ Fragment.bsMatchOps := noBsm _ opMem
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' h
  have mem := List.mem_of_getElem? hm
  obtain ⟨plan, prepared, -⟩ := LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨bytes, d, hd, hmd, atomsIn⟩ := compiled_decoded compiled linked prepared mem
  have tables : TablesNarrow m := by
    obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp hm
    rw [← eq]
    exact (first_untabled_module_ok ht tge i hi).1
  exact lower_f0 hd hmd atomsIn tables (litsTotal i m hm) hctx insAt
    (projects_certified ne177 notFloat notStart notBsm (Narrow.CompileSpec.f0Instr compiled m mem ins (List.mem_of_getElem? insAt))) hpc

/-- **`DECODE-PROJ` in the certified build**: `check_narrow` (`first_wide_module`,
`first_untabled_module`) gives the narrow check's table facts, so the reference front end projects
every program the certified build compiles. -/
theorem CompileSpec.sourceProjects {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    {link : Linkage} (linked : link.names = st.core.atom_table.val)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan))
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i))
    (litsTotal : ∀ k m, st.beam.modules.val[k]? = some m → ∀ i, i < m.literals.val.length →
      ∃ v, (moduleLiterals link st.beam.modules.val k)[i]? = some (some v)) :
    ∃ raw names, LiftSourceNames.projectModules link plan
      (moduleLiterals link st.beam.modules.val) = some (raw, names) := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  obtain ⟨⟨narrow, _, _, _⟩, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' h
  have untabled := first_untabled_module_ok ht tge
  refine sourceProjects_narrow compiled linked prepared inFragment
    (fun m mem => ?_)
    (fun m mem ins inside ne177 notFloat notStart notBsm =>
      projects_certified ne177 notFloat notStart notBsm (Narrow.CompileSpec.f0Instr compiled m mem ins inside)) litsTotal (fun i j m m' hm hm' same => ?_)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact (untabled i hi).1
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hm'
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact absurd same.symm ((untabled i hi).2 j hj lt)
    · exact eq
    · exact absurd same ((untabled j hj).2 i hi gt)

end BeamcProofs.Top.DecodeProj
