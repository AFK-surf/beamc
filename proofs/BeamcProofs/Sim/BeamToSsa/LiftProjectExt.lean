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

private theorem boxedFor_of_bool {f : ssa.SsaFunction} {d : List ssa.ValId}
    (h : CoreToFullSsa.boolRep f d = some false) : CoreToFullSsa.boxedFor f d = false := by
  rcases d with _ | ⟨dst, _ | ⟨d2, rest⟩⟩
  · simp [CoreToFullSsa.boolRep] at h
  · simp only [CoreToFullSsa.boolRep, CoreToFullSsa.boxedFor] at h ⊢
    split at h <;> simp_all
  · simp [CoreToFullSsa.boolRep] at h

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
          all_goals try (cases ‹ssa.TypeTest›)
          all_goals dsimp only at lifted ⊢
          all_goals first
            | (obtain ⟨test, ht, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨boxed, hb, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨failure, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain rfl := Option.some.inj lifted
               simp only [ht, hb, hf, Option.bind_eq_bind, Option.bind_some]
               rfl)
            | (rw [CoreToFullSsa.liftPrimitiveWithOperands_eq] at lifted
               obtain ⟨x, hx, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨⟨p, ops⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
               obtain ⟨failure, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain rfl := Option.some.inj lifted
               simp only [hp, hf, Option.bind_eq_bind, Option.bind_some]
               simp only [CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.prim,
                 Option.some.injEq, Prod.mk.injEq] at hp
               obtain ⟨rfl, rfl⟩ := hp
               simp [primitiveBlock, CoreToFullSsa.primitiveBlock, lowerBlock, CoreToFullSsa.ofExt,
                 CoreToFullSsa.toExt, CoreToFullSsa.boxResult, boxedFor_of_bool bool, CoreToFullSsa.extCmp_cmpOfExt]
               done)
            | (exact absurd hi (Option.isSome_iff_ne_none.mp rfl))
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
