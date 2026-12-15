import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Sim.BeamToSsa.LiftF0Compact

/-! # The lift's extended rows project to `programExt`

`LiftVertical.lowerBlock` lowers a lift row with the row functions `programExt` uses
(`CoreToFullSsa.lowerPrimitive`, `CoreToFullSsa.lowerSelect`). So wherever a lift row lowers, it
lowers to the row `programExt` emits for the same source instruction or terminator. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Spec FullMachine
open Aeneas.Std BeamcCore.Opt BeamcProofs.Opt.Extracted

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-- **Row agreement** on the rows of the narrow fragment (`LiftF0Compact.F0Emit`): a lift row that
lowers is the row `instrExt` emits. A guard primitive's destination is a raw Boolean. -/
theorem instr_lower_f0 {direct : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {i : ssa.SsaInstr} {row : LiftSsaExt.Block} (pc : Nat) (resume : Option FullSsa.Edge)
    (shape : LiftF0Compact.F0Emit direct i)
    (typed : ∀ dsts op args, i = .Prim dsts op args none → CoreToFullSsa.boolRep f dsts.val = some false)
    (lifted : LiftSsaExt.instr names f base entry i link = some row)
    (covered : (lowerBlock row pc).isSome) :
    CoreToFullSsa.instrExt names f base entry i link resume = lowerBlock row pc := by
  unfold LiftSsaExt.instr at lifted
  unfold CoreToFullSsa.instrExt
  rcases hc : CoreToFullSsa.callEdge i with _ | ⟨ordinary, edge⟩
  · simp only [hc] at lifted ⊢
    rcases hi : CoreToFullSsa.instr f base entry i link with _ | body
    · simp only [hi] at lifted ⊢
      cases i
      all_goals try (simp only [LiftF0Compact.F0Emit] at shape; done)
      all_goals try (simp at lifted; done)
      case Prim dsts op args fail =>
        cases fail with
        | some _ => simp only [LiftF0Compact.F0Emit] at shape
        | none =>
          have bool := typed dsts op args rfl
          have guard := shape.2
          cases op <;> simp only [LiftF0Compact.GuardPrim] at guard
          all_goals trace_state
          all_goals sorry
      all_goals trace_state
      all_goals sorry
    · cases body with
      | prim body =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        unfold primitiveBlock at covered ⊢
        unfold CoreToFullSsa.primitiveBlock
        cases hr : (CoreToFullSsa.rawFailure i).bind (CoreToFullSsa.exceptionTarget f base) with
        | some handler => simp [hr, lowerBlock] at covered
        | none => simp only [hr]; rfl
      | control term =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        rfl
      | ext body =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        rfl
  · simp only [hc] at lifted ⊢
    cases ht : CoreToFullSsa.exceptionTarget f base edge with
    | some handler =>
      simp only [ht] at lifted
      obtain ⟨call, _, h⟩ := Option.bind_eq_some_iff.mp lifted
      split at h
      · obtain rfl := Option.some.inj h
        simp [lowerBlock] at covered
      · cases h
    | none =>
      simp only [ht] at lifted ⊢
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp lifted
      rw [hb]
      rfl

end BeamcProofs.Sim.BeamToSsa.LiftVertical
