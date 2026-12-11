import BeamcProofs.SsaSym.ExecCongr

/-!
# Extended rows as barriers

An extended row (`ExtBlock`) reads a static set of register slots (`ExtBlock.reads`: its
operands, the arguments of every edge it may take, and a protected call's operands). Two states
related by any register relation `R` that keeps one frame and agree pointwise on those slots
step to related states with the same trace (`execExt_barrier`). A landing row reads the caught
exception, which `StateRel` already equates (`FrameRel` is equality outside the registers).
This is `exec_congr` restated on slots.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

/-- The register slots an extended row reads (`Operand.param (slot + 1)` reads `slot`). -/
def _root_.BeamcProofs.Spec.FullSsa.ExtBlock.reads (e : ExtBlock) : List Nat :=
  (blockReads (.ext e)).filterMap fun
    | .param (slot + 1) => some slot
    | _ => none

/-- An extended row is a barrier: related states that agree on the slots it reads step to
related states. -/
theorem execExt_barrier {World : Type} {R : Regs} (rel : RegRel R) (runtime : Runtime World)
    (p : Program) (e : ExtBlock) {s₁ s₂ : State World} (states : StateRel R s₁ s₂)
    (agree : ∀ k ∈ e.reads, s₁.frame.regs k = s₂.frame.regs k) :
    StepRel (StateRel R) (execExt runtime p s₁ e) (execExt runtime p s₂ e) := by
  refine exec_congr rel runtime p (.ext e) states fun o member => ?_
  cases o with
  | constant value => rfl
  | param id =>
    cases id with
    | zero => rfl
    | succ slot =>
      have read : slot ∈ e.reads := List.mem_filterMap.mpr ⟨_, member, rfl⟩
      simp only [Operand.read, agree _ read]

end BeamcProofs.SsaSym
