import BeamcProofs.Opt.Extracted.UnboxScalarInts
import BeamcProofs.Opt.Extracted.UnboxScalarArithmetic

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Instructions Values read_row)

def arithmeticRow (op : U8) (dst left right : ssa.ValId) : ssa.SsaInstr :=
  if op = 0#u8 then .Add dst left right none
  else if op = 1#u8 then .Sub dst left right none
  else .Mul dst left right none

/-- Successful arithmetic emission appends exactly the raw arithmetic and
its boxed copy. The chosen slots are those read from the production shadow
table for the classified instruction and operands. -/
theorem arithmetic_emission {nv i j : Usize} {kinds : Kinds} {live : opt.util.BitSet}
    {shadow defs : Values} {unreach : U32} {old out after : Instructions} {n count : U32}
    {instruction : ssa.SsaInstr} {dst l r raw sl sr : ssa.ValId} {op : U8}
    (fetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old i = ok instruction)
    (defined : opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok defs)
    (single : defs.len = 1#usize)
    (destination : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) defs 0#usize = ok dst)
    (inside : (UScalar.cast .Usize dst : Usize) < nv)
    (member : opt.util.BitSet.contains live (UScalar.cast .Usize dst) = ok true)
    (classified : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.unbox.Kind)
      kinds (UScalar.cast .Usize dst) = ok (.Arith op l r))
    (rawDst : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
      shadow (UScalar.cast .Usize dst) = ok raw)
    (rawLeft : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
      shadow (UScalar.cast .Usize l) = ok sl)
    (rawRight : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
      shadow (UScalar.cast .Usize r) = ok sr)
    (run : opt.unbox.unbox_ints_loop7_loop1.body nv kinds live shadow unreach old n out i =
      ok (cont (count, after, j))) :
    after.val = out.val ++ [arithmeticRow op raw sl sr, .BoxI64 dst raw] := by
  simp only [opt.unbox.unbox_ints_loop7_loop1.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  have lifted (id : ssa.ValId) : lift (UScalar.cast .Usize id) =
      (ok (UScalar.cast .Usize id) : Result Usize) := rfl
  simp only [fetch, defined, single, destination, lifted, inside, member, classified, rawDst, rawLeft,
    rawRight, bind_ok, ↓reduceIte] at run
  have row (op : U8) :
      (if op = 0#u8 then ok (.Add raw sl sr none)
        else if op = 1#u8 then ok (.Sub raw sl sr none) else ok (.Mul raw sl sr none)) =
      ok (arithmeticRow op raw sl sr) := by
    unfold arithmeticRow
    split <;> simp_all
  rw [row, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, first, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨_, boxed, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨_, _, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  cases Result.ok_injective emitted
  obtain ⟨_, finalized, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [↓reduceIte] at finalized
  cases Result.ok_injective finalized
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  rw [push_ok _ _ _ boxed, push_ok _ _ _ first, List.append_assoc]
  rfl

end BeamcProofs.Opt.Extracted.UnboxScalar
