import BeamcProofs.Opt.FullPassSound.Fold.Instructions
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt

/-- Successive exact changes visit the instruction slots in order. -/
inductive InstructionSweep (atoms : Slice String) (facts : opt.facts.Facts) (fi row : Usize)
    (start : Usize) (initial : Functions) : Nat → Functions → Prop where
  | start : InstructionSweep atoms facts fi row start initial start.val initial
  | next {index : Usize} {before after : Functions} :
      InstructionSweep atoms facts fi row start initial index.val before →
      InstructionChange atoms facts fi row index before after →
      InstructionSweep atoms facts fi row start initial (index.val + 1) after

theorem fold_instruction_sweep {atoms : alloc.vec.Vec String} {fi row limit start : Usize}
    {facts : opt.facts.Facts} {functions updated : Functions}
    (within : start.val ≤ limit.val)
    (run : opt.fold.fold_function_loop0_loop1 atoms functions fi facts row limit start = ok updated) :
    InstructionSweep atoms.deref facts fi row start functions limit.val updated := by
  unfold opt.fold.fold_function_loop0_loop1 at run
  refine Extracted.loop_partial _
    (fun state => state.2.val ≤ limit.val ∧
      InstructionSweep atoms.deref facts fi row start functions state.2.val state.1)
    (InstructionSweep atoms.deref facts fi row start functions limit.val)
    ?_ _ ⟨within, .start⟩ _ run
  rintro ⟨arena, index⟩ ⟨bounded, sweep⟩
  constructor
  · intro final done
    change opt.fold.fold_function_loop0_loop1.body atoms fi facts row limit arena index =
      ok (.done final) at done
    simp only [opt.fold.fold_function_loop0_loop1.body] at done
    split at done
    · simp [BeamcProofs.Ssa.bind_eq_ok] at done
    · rename_i outside
      have endIndex : index.val = limit.val := by
        change ¬ index.val < limit.val at outside
        exact Nat.le_antisymm bounded (Nat.le_of_not_gt outside)
      cases Result.ok_injective done
      exact endIndex ▸ sweep
  · rintro ⟨after, k⟩ step
    obtain ⟨changed, advanced⟩ := fold_instruction_body step
    have active : index.val < limit.val := by
      change opt.fold.fold_function_loop0_loop1.body atoms fi facts row limit arena index =
        ok (.cont (after, k)) at step
      simp only [opt.fold.fold_function_loop0_loop1.body] at step
      split at step
      · assumption
      · cases Result.ok_injective step
    exact ⟨advanced.symm ▸ Nat.succ_le_of_lt active, advanced.symm ▸ .next sweep changed⟩

/-- The exec-enabled branch runs the same production instruction loop. -/
theorem fold_instruction_loop_exec (atoms : alloc.vec.Vec String) (functions : Functions)
    (fi : Usize) (facts : opt.facts.Facts) (b ni i : Usize) :
    opt.fold.fold_function_loop0_loop0 atoms functions fi facts.vals facts.rets facts.exec facts.accepted b ni i =
    opt.fold.fold_function_loop0_loop1 atoms functions fi facts b ni i := by
  cases facts
  rfl

end BeamcProofs.Opt.FullPassSound.Fold
