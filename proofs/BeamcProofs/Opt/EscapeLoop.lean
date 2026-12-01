import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow Lean.Order Aeneas.Data.Coinductive

namespace BeamcProofs.Opt.Escape

unseal Result

/-- Induct over successful loop executions. Failure and divergence have no successful
result, so this rule needs a state invariant and does not need a termination bound. -/
theorem loop_success {α β : Type} (body : α → Result (ControlFlow α β))
    (I : α → Prop) (Q : β → Prop)
    (hcont : ∀ x x', I x → body x = ok (cont x') → I x')
    (hdone : ∀ x y, I x → body x = ok (done y) → Q y) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  refine loop.fixpoint_induct body (fun run => ∀ x y, I x → run x = ok y → Q y) ?_ ?_
  · refine admissible_pi_apply (fun x (r : Result β) => ∀ y, I x → r = ok y → Q y) ?_
    intro x c hc hgood y hx hret
    have hmem := ITree.csup_ret_mem (E := RustEffect) (R := β) (c := c) (value := y) hc hret
    exact hgood _ hmem y hx rfl
  · intro run ih x y hx hr
    rw [Ssa.bind_eq_ok] at hr
    obtain ⟨step, hstep, hr⟩ := hr
    cases step with
    | cont x' => exact ih x' y (hcont x x' hx hstep) hr
    | done z =>
      simp at hr
      subst y
      exact hdone x z hx hstep

end BeamcProofs.Opt.Escape
