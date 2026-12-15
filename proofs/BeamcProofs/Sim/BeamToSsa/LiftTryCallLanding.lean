import BeamcProofs.Sim.BeamToSsa.LiftEmissionAppend
import BeamcProofs.Sim.BeamToSsa.LiftTryCallHandler
import BeamcProofs.Sim.BeamToSsa.LiftTryCallSaved
import BeamcProofs.Sim.BeamToSsa.LiftTryLandings

/-! Real call sites of the handler landing: in the protected call example,
`g(nil)`'s `+` raises `badarith`, which unwinds to the caller's `try`
handler. The source passes the handler's label and then reads the exception
with `try_case`; the target follows its trampoline to the linked reader.
Both steps are `ContinuingSite`s from the production lift. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallLanding (a) : LiftMixed.ProgOf (core a) := ⟨none⟩

set_option maxHeartbeats 2500000

/-- The linked reader's frame: the trampoline has passed the saved entry
parameter in slot 3. -/
theorem lifted_landing (value : FullVal) (extra : Nat) :
    ssaLanding .lifted value extra =
      ⟨⟨⟨31, 5⟩, (ssaCaught .lifted value extra).frame.regs.write 3 value, [],
        some (Stage.lifted.callEdge.handler, badarith)⟩, [], process extra⟩ := by
  unfold ssaLanding
  rw [ite_eq_left rfl]
  rfl

/-- Both machines at the handler's `try_case`: the source past the label, the
target at the linked reader, each holding the caught `badarith`. -/
def casePlacement (value : FullVal) (extra : Nat) :
    FramePlacement (core atomVector) (sourceState value extra 9).frame (ssaLanding .lifted value extra).frame :=
  casePlacementOf value badarith

/-- The caught exception arrives at the handler's label; the source passes it. -/
theorem handler_label (value : FullVal) (extra : Nat) :
    ContinuingSite runtime raw Stage.lifted.code (core atomVector) (beamCaught value extra)
      (ssaCaught .lifted value extra) (some 0) :=
  .landingLabel ⟨sourceHandler, Stage.lifted.callEdge.handler, badarith, rfl, rfl, rfl, .inl rfl, rfl, rfl,
    case_origin value badarith⟩ rfl rfl
    (by change raw.fetch ⟨31, 11⟩ = some (.reference (.jump 12)); with_unfolding_all rfl)

private def caseRegs (value : FullVal) (extra : Nat) : RegFile :=
  (((((ssaCaught .lifted value extra).frame.regs.write 3 value).write 7 (.atom (Beam.classAtom badarith.cls))).write 8
    badarith.reason).write 9 (.rawStacktrace badarith.cls badarith.stacktrace))

/-- `try_case` reads the exception while the target takes its trampoline to
the linked reader; both resume after the production dispatch. -/
theorem handler_case (value : FullVal) (extra : Nat) :
    ContinuingSite runtime raw Stage.lifted.code (core atomVector) (sourceState value extra 9)
      (ssaCaught .lifted value extra) := by
  refine LiftTryLandings.try_landing (casePlacement value extra) (y := 1#u32) (slot := 1025)
    (writes := [7, 8, 9]) (regs := caseRegs value extra) rfl rfl rfl case_dispatch rfl
    (by show (12#usize : Usize) < 16#usize; decide) ?_ rfl rfl rfl rfl rfl
    (source_case value extra) (by rw [lifted_landing]; exact target_landing .lifted)
    (by rw [lifted_landing]; rfl) (by change context.offsets[12 + 1]? = some (12 + 1); with_unfolding_all rfl) ?_ ?_
  · rw [lifted_landing]
    exact LandingPrefix.jump (by with_unfolding_all rfl) (by with_unfolding_all rfl) (LandingPrefix.done _)
  · intro row atRow
    obtain rfl := Option.some.inj atRow.symm
    exact List.prefix_rfl
  · constructor
    · intro i within id bound
      change i < 3 at within
      rcases i with _ | _ | _ | i
      all_goals first
        | omega
        | (cases bound; with_unfolding_all rfl)
    · intro i within id bound
      change i < 2 at within
      rcases i with _ | _ | i
      · cases bound
        with_unfolding_all rfl
      · cases bound
      · omega
    · intro i within id bound
      change i < 3 at within
      rcases i with _ | _ | _ | i
      all_goals first
        | omega
        | (cases bound; with_unfolding_all rfl)
    · intro i within id bound
      change i < 2 at within
      rcases i with _ | _ | i
      · cases bound
        with_unfolding_all rfl
      · cases bound
      · omega
    · intro i within id bound
      change i < 0 at within
      omega
    · intro i within id bound
      change i < 0 at within
      omega

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
