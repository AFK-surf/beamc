import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.Narrow

/-! # No `send` under a handler (`RECV-SEND-CAUGHT`)

Outside a handler the lifter emits `Send` for a `send` (20). Under one it emits a call of the builtin `erlang:'!'/2`
with an exception edge. The two are different events of the runtime (`evSend` of `Runtime.send`, `evBif` of
`Runtime.invokeBif`), so the runs do not agree there. The narrow certified build refuses such a program
(`ssa.program.caught_send`), and `sendsUncaught_of_narrow` states that alone: nothing here says that a program has no
`apply`, which `Narrow.KeptProgram` says too.
-/

namespace BeamcProofs.Top.NarrowSends

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Top.Narrow
open private vidx_eq vlen cast_u32_usize str_eq_self from BeamcProofs.Top.Narrow

/-- **The lifted program calls no `erlang:'!'/2` with an exception edge.** -/
def SendsUncaught (core : ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ (dst : ssa.ValId) (m fn : U32) (args : alloc.vec.Vec ssa.ValId)
    (edge : ssa.BlockId), ssa.SsaInstr.CallBif dst m fn args (some edge) ∈ b.instrs.val →
    ¬ (core.atom_table.val[m.val]? = some "erlang" ∧ core.atom_table.val[fn.val]? = some "!")

/-- A kept builtin call with an exception edge is not `erlang:'!'/2`. -/
theorem kept_callBif_not_send {pr : ssa.SsaProgram} {vt : Slice ssa.ValType} {d : ssa.ValId} {m fn : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId} (h : Kept pr vt (.CallBif d m fn args (some edge))) :
    ¬ (pr.atom_table.val[m.val]? = some "erlang" ∧ pr.atom_table.val[fn.val]? = some "!") := by
  rintro ⟨hm, hf⟩
  obtain ⟨mIn, mAt⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨fIn, fAt⟩ := List.getElem?_eq_some_iff.mp hf
  have lt1 : UScalar.cast .Usize m < alloc.vec.Vec.len pr.atom_table := by
    show (UScalar.cast .Usize m).val < (alloc.vec.Vec.len pr.atom_table).val
    rw [cast_u32_usize, vlen]; exact mIn
  have lt2 : UScalar.cast .Usize fn < alloc.vec.Vec.len pr.atom_table := by
    show (UScalar.cast .Usize fn).val < (alloc.vec.Vec.len pr.atom_table).val
    rw [cast_u32_usize, vlen]; exact fIn
  have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice String) pr.atom_table
      (UScalar.cast .Usize m) = ok "erlang" := by
    rw [vidx_eq (by rw [cast_u32_usize]; exact mIn)]
    simp only [cast_u32_usize, mAt]
  have i2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice String) pr.atom_table
      (UScalar.cast .Usize fn) = ok "!" := by
    rw [vidx_eq (by rw [cast_u32_usize]; exact fIn)]
    simp only [cast_u32_usize, fAt]
  have e1 := str_eq_self "erlang" (toStr "erlang") (by first | rfl | decide +kernel)
  have e2 := str_eq_self "!" (toStr "!") (by first | rfl | decide +kernel)
  have sent : ssa.program.caught_send pr m fn true = ok true := by
    unfold ssa.program.caught_send
    simp only [lift, bind_ok, ↓reduceIte, lt1, lt2, i1, i2, e1, e2]
  unfold Kept ssa.program.refused_instr at h
  obtain ⟨refused, run, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have run' : ssa.program.caught_send pr m fn true = ok refused := by
    first | exact run | simpa [core.option.Option.is_some] using run
  obtain rfl : true = refused := Result.ok_injective (sent.symm.trans run')
  simp at h

/-- **`RECV-SEND-CAUGHT` in the narrow certified build.** -/
theorem sendsUncaught_of_narrow {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : ssa.program.check_narrow prog core true = ok (.Ok ())) : SendsUncaught core :=
  fun f fMem b bMem _ _ _ _ _ mem => kept_callBif_not_send (((check_narrow_ok narrow).2.1 f fMem b bMem).2.1 _ mem)

end BeamcProofs.Top.NarrowSends
