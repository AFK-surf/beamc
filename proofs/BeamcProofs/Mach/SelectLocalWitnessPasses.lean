import BeamcProofs.Mach.SelectLocalPeephole
import BeamcProofs.Mach.SelectLocalWitnessPipeline

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.Sim (LabelAt)
private theorem cleanup_refines :
    CfgRefines .LinuxX86_64 mach.X86_REGS.sp rawRows cleanedRows := by
  have unused (label : U32) (pc : Nat) :
      rawRows[pc]? ≠ some (.Jmp label) ∧ ∀ cc, rawRows[pc]? ≠ some (.Jcc cc label) := by
    constructor
    · intro branch
      have bound := BeamcProofs.Sim.getSome_lt branch
      change pc < 3 at bound
      interval_cases pc <;> cases branch
    · intro cc branch
      have bound := BeamcProofs.Sim.getSome_lt branch
      change pc < 3 at bound
      interval_cases pc <;> cases branch
  obtain ⟨_, layout⟩ := dead_labels_layout (remove := fun _ => true)
    (input := rawRows) (output := cleanedRows) (by rfl) (fun label _ pc => unused label pc)
  exact layout.toCfgRefines

def valid (rows : List mach.MachOp) (jumpTables : Slice mach.JumpTable) (labels : U32) : Prop :=
  (rows = rawRows ∨ rows = cleanedRows) ∧ jumpTables = tables ∧ labels = 4#u32

private theorem splitInput {ops : Slice mach.MachOp}
    (h : ops.val = rawRows ∨ ops.val = cleanedRows) :
    ops = raw.deref ∨ ops = clean.deref := by
  rcases h with left | right
  · exact .inl (Slice.ext _ _ left)
  · exact .inr (Slice.ext _ _ right)

/-- The concrete invariant is closed under the actual pass results. It
    supplies both bounded CFG loops and the local and tail-pass callbacks. -/
theorem sound : PeepholeSound .LinuxX86_64 mach.X86_REGS valid := by
  constructor
  · rintro input tabs labels changed out updated ⟨rows, rfl, rfl⟩ run
    rcases splitInput rows with rfl | rfl
    · cases Result.ok_injective (run.symm.trans threadRaw)
      exact ⟨CfgRefines.refl _ _ _, Or.inl rfl, rfl, rfl⟩
    · cases Result.ok_injective (run.symm.trans threadClean)
      exact ⟨CfgRefines.refl _ _ _, Or.inr rfl, rfl, rfl⟩
  · rintro input tabs labels out changed ⟨rows, rfl, rfl⟩ run
    rcases splitInput rows with rfl | rfl
    · cases Result.ok_injective (run.symm.trans simplifyRaw)
      rw [deref_val]
      exact ⟨cleanup_refines, Or.inr rfl, rfl, rfl⟩
    · cases Result.ok_injective (run.symm.trans simplifyClean)
      rw [deref_val]
      exact ⟨CfgRefines.refl _ _ _, Or.inr rfl, rfl, rfl⟩
  · rintro input tabs labels out ⟨rows, rfl, rfl⟩ run
    rcases splitInput rows with rfl | rfl
    · cases Result.ok_injective (run.symm.trans localRaw)
      rw [deref_val]
      exact ⟨CfgRefines.refl _ _ _, Or.inl rfl, rfl, rfl⟩
    · cases Result.ok_injective (run.symm.trans localClean)
      rw [deref_val]
      exact ⟨CfgRefines.refl _ _ _, Or.inr rfl, rfl, rfl⟩
  · rintro input tabs labels out changed next ⟨rows, rfl, rfl⟩ run
    rcases splitInput rows with rfl | rfl
    · cases Result.ok_injective (run.symm.trans tailsRaw)
      exact ⟨fun h => Bool.noConfusion h, Or.inl rfl, rfl, rfl⟩
    · cases Result.ok_injective (run.symm.trans tailsClean)
      exact ⟨fun h => Bool.noConfusion h, Or.inr rfl, rfl, rfl⟩

end BeamcProofs.Mach.SelectRefinement.LocalWitness
