import BeamcProofs.Opt.Extracted.UnboxScalarEmit
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Instructions Values)

/-- A selected parameter is replaced at its existing parameter position,
with a box written at the start of the target block for its old uses. -/
theorem parameter_emission {nv i j : Usize} {kinds : Kinds} {live : opt.util.BitSet}
    {shadow params prior newParams : Values} {unreach : U32} {out after : Instructions} {n count : U32}
    {param raw : ssa.ValId}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) params i = ok param)
    (inside : (UScalar.cast .Usize param : Usize) < nv)
    (member : opt.util.BitSet.contains live (UScalar.cast .Usize param) = ok true)
    (classified : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.unbox.Kind)
      kinds (UScalar.cast .Usize param) = ok .Param)
    (rawRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
      shadow (UScalar.cast .Usize param) = ok raw)
    (run : opt.unbox.unbox_ints_loop7_loop0.body nv kinds live shadow unreach params n out prior i =
      ok (cont (count, after, newParams, j))) :
    newParams.val = prior.val ++ [raw] ∧ after.val = out.val ++ [.BoxI64 param raw] := by
  simp only [opt.unbox.unbox_ints_loop7_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  have lifted : lift (UScalar.cast .Usize param) = (ok (UScalar.cast .Usize param) : Result Usize) := rfl
  have eqParam : opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq .Param .Param = ok true := by
    simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq]
  simp only [read, lifted, inside, member, classified, rawRead, eqParam, bind_ok, ↓reduceIte] at run
  obtain ⟨⟨_, _, _⟩, packed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, newParam, packed⟩ := (bind_eq_ok _ _ _).mp packed
  obtain ⟨_, box, packed⟩ := (bind_eq_ok _ _ _).mp packed
  obtain ⟨_, _, packed⟩ := (bind_eq_ok _ _ _).mp packed
  cases Result.ok_injective packed
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨push_ok _ _ _ newParam, push_ok _ _ _ box⟩

theorem constant_emission {nv i j : Usize} {kinds : Kinds} {live : opt.util.BitSet}
    {shadow defs : Values} {unreach : U32} {old out after : Instructions} {n count : U32}
    {dst raw : ssa.ValId} {value : I64}
    (fetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old i =
      ok (.ConstSmall dst value))
    (defined : opt.ir.instr_defs (.ConstSmall dst value) (alloc.vec.Vec.new ssa.ValId) = ok defs)
    (single : defs.len = 1#usize)
    (destination : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) defs 0#usize = ok dst)
    (inside : (UScalar.cast .Usize dst : Usize) < nv)
    (member : opt.util.BitSet.contains live (UScalar.cast .Usize dst) = ok true)
    (classified : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.unbox.Kind)
      kinds (UScalar.cast .Usize dst) = ok (.Const value))
    (rawRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
      shadow (UScalar.cast .Usize dst) = ok raw)
    (run : opt.unbox.unbox_ints_loop7_loop1.body nv kinds live shadow unreach old n out i =
      ok (cont (count, after, j))) :
    count = n ∧ after.val = out.val ++ [.ConstSmall dst value, .ConstSmall raw value] := by
  simp only [opt.unbox.unbox_ints_loop7_loop1.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  have lifted : lift (UScalar.cast .Usize dst) = (ok (UScalar.cast .Usize dst) : Result Usize) := rfl
  have clone : ssa.SsaInstr.Insts.CoreCloneClone.clone (.ConstSmall dst value) =
      ok (.ConstSmall dst value) := MergeBlocks.clone_instr _
  simp only [fetch, defined, single, destination, lifted, inside, member, classified, rawRead,
    clone, bind_ok, ↓reduceIte] at run
  obtain ⟨⟨_, _, _⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, retained, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨_, raw, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  cases Result.ok_injective emitted
  obtain ⟨_, finalized, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [↓reduceIte] at finalized
  cases Result.ok_injective finalized
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  refine ⟨rfl, ?_⟩
  rw [push_ok _ _ _ raw, push_ok _ _ _ retained, List.append_assoc]
  rfl

end BeamcProofs.Opt.Extracted.UnboxScalar
