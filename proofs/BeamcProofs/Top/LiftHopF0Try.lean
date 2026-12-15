import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftF0Sites

/-! **`FamilySitesF0 .try` (Front C).** On F0 the only `try`-family source instruction is the
`function_clause` raise `func_info` lowers to (`f0_lowered`). A reachable state of a handler-free
F0 entry has no handler and no protected continuation (`f0Unhandled`), so that raise exits
(`LiftF0Sites.raise_exits`): it never continues, and the family has no continuing site. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- **`FamilySitesF0 .try`**: no `try`-family instruction of a reachable F0 state continues. -/
theorem try_f0 (placedOrLabel : F0PlacedOrLabel) (placed : F0Placed) : FamilySitesF0 .try := by
  intro bridge pending World runtime core _ real lifted folded entry linkedEntry setting allowed _ _ _
    noHandlers uncaught empty _ entryAgree s t s' events instruction reached _ fetched family agree step
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
      empty entryAgree s t reached agree with placedSite | label
  · obtain ⟨site⟩ : Nonempty (LiftMixed.FramePlacement core s.frame t.frame) := placedSite
    obtain ⟨ins, first, rest, code, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting allowed site fetched
    have f0 := placed runtime core real lifted folded s.frame t.frame ins setting allowed site code
    rcases f0_lowered f0 lowered with ⟨_, hl⟩ | ⟨_, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, _, _, _, _, _, _, hl⟩ |
        ⟨_, _, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, hl⟩
    all_goals
      obtain ⟨rfl, -⟩ := List.cons.inj hl
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, Option.map_some, Option.getD_some] at image
      subst image
    all_goals try (simp [LiftIndirect.foldInstruction, instrFamily, primFamily] at family; done)
    -- the `function_clause` raise exits
    have fetchedAt : folded.fetch s.frame.point =
        some (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))) := by
      simpa [LiftIndirect.foldInstruction] using fetched
    have beam : LiftGuard.sourceStep runtime folded s = s.raise ⟨.error, .atom atomFunctionClause, .nil⟩ := by
      rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt]
      simp [FullBeam.exec, FullBeam.Src.read]
    rw [beam] at step
    exact (LiftF0Sites.raise_exits clear stackClear step).elim
  · rw [pending runtime core real lifted folded s t setting allowed label] at fetched
    cases fetched
    simp [instrFamily] at family

end BeamcProofs.Top.LiftHopGeneric
