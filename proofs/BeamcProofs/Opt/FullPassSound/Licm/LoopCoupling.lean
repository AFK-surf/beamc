import BeamcProofs.Opt.FullPassSound.Gvn.Dominance

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open Lean.Order Aeneas.Data.Coinductive
open BeamcProofs.Ssa (bind_eq_ok)

unseal Result in
/-- Successful traversal of one extracted loop can be replayed through a
second representation when each step preserves the relation. -/
theorem loop_follows {α β γ : Type} (left : α → Result (ControlFlow α γ))
    (right : β → Result (ControlFlow β γ)) (relates : α → β → Prop)
    (continues : ∀ {x y a}, relates x y → left x = ok (cont a) →
      ∃ b, right y = ok (cont b) ∧ relates a b)
    (finishes : ∀ {x y out}, relates x y → left x = ok (done out) →
      right y = ok (done out)) :
    ∀ {x y out}, relates x y → loop left x = ok out → loop right y = ok out := by
  refine loop.fixpoint_induct left
    (fun run => ∀ {x y out}, relates x y → run x = ok out → loop right y = ok out) ?_ ?_
  · refine admissible_pi_apply (fun x (r : Result γ) =>
      ∀ {y out}, relates x y → r = ok out → loop right y = ok out) ?_
    intro x chain chainOk agrees y out held result
    exact agrees _ (ITree.csup_ret_mem chainOk result) held rfl
  · intro run ih x y out held result
    rw [bind_eq_ok] at result
    obtain ⟨step, executed, result⟩ := result
    cases step with
    | done value =>
      rw [loop.eq_1, finishes held executed, Aeneas.Std.bind_ok]
      exact result
    | cont next =>
      obtain ⟨advance, executes, held⟩ := continues held executed
      rw [loop.eq_1, executes, Aeneas.Std.bind_ok]
      exact ih held result

end BeamcProofs.Opt.FullPassSound.Licm
