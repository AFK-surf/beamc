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

private theorem handler_step {before after : FnLift} {i j : Usize}
    (bound : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.bend 2#usize =
      ok 16#usize)
    (inside : i < 16#usize) (active : core.option.Option.is_some before.cur = true)
    (ran : LiftCfgSim.blockBody input 2#usize (before, i) = ok (.cont (after, j))) :
    LiftCfgSim.EmissionSteps input 2#usize (before, i) (after, j) := by
  have dispatch := ran
  simp only [LiftCfgSim.blockBody, FnLift.lift_block_loop2.body, bound, bind_ok, ite_eq_left inside,
    active, ite_true] at dispatch
  obtain ⟨⟨outcome, updated⟩, emittedStep, dispatch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
  | Ok consumed =>
    change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue consumed)) _ = _ at dispatch
    rw [bind_ok] at dispatch
    obtain ⟨width, widthRun, dispatch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    obtain ⟨index, indexRun, dispatched⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    have pair : (updated, index) = (after, j) := by simpa using dispatched
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have widthEq := UScalar.add_equiv 1#usize consumed
    have indexEq := UScalar.add_equiv i width
    rw [widthRun] at widthEq
    rw [indexRun] at indexEq
    refine .next .refl ran emittedStep ?_
    simp at widthEq indexEq
    change index.val = i.val + 1 + consumed.val
    omega

private theorem handler_path :
    LiftCfgSim.EmissionSteps input 2#usize (handlerCursor, 12#usize) (callerEmitted, 16#usize) := by
  have step (i : Nat) (inside : i < 4) :
      LiftCfgSim.EmissionSteps input 2#usize (handlerCursors i, handlerIndex i)
        (handlerCursors (i + 1), handlerIndex (i + 1)) := by
    have block := handler_block i inside
    rcases i with _ | _ | _ | _ | i
    all_goals try omega
    all_goals exact handler_step (by with_unfolding_all rfl) (by with_unfolding_all decide) rfl block
  exact LiftCfgSim.EmissionSteps.append (LiftCfgSim.EmissionSteps.append (LiftCfgSim.EmissionSteps.append (step 0 (by decide))
    (step 1 (by decide))) (step 2 (by decide))) (step 3 (by decide))

/-- The `try_case` is the first instruction of the emitted handler block. -/
theorem case_emits : linked.emitsIn 2#usize 12#usize handlerCursor :=
  ⟨3#usize, afterBody, callerEmitted, (handlerCursor, 12#usize), (callerEmitted, 16#usize),
    .emit info_schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ body_emit rfl, handler_emit, rfl, .refl,
    handler_started, .refl, handler_path, handler_done⟩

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
    FramePlacement (core atomVector) (sourceState value extra 9).frame (ssaLanding .lifted value extra).frame where
  fn := caller
  lifted := linked
  context := context
  block := 2#usize
  bytecode := 12#usize
  state := handlerCursor
  base := 0
  offset := 0
  current := 3#u32
  dense := 2#u32
  original := handlerEnd
  prefixRow := handlerStart
  row := caller.blocks.val[2]
  entry := caller.blocks.val[0]
  visited := visited
  sameModule := by with_unfolding_all rfl
  sourcePc := by with_unfolding_all rfl
  emission := case_emits
  active := rfl
  prefixAt := rfl
  originalAt := rfl
  reachable := (visited_rows 3).mp (by change 2#u32 ≠ ssa.verify.NONE; with_unfolding_all decide)
  visitedWidth := rfl
  visitedRows := visited_rows
  rank := by with_unfolding_all rfl
  sourceMod := by with_unfolding_all rfl
  functionMod := by with_unfolding_all rfl
  linked := by with_unfolding_all rfl
  rowAt := rfl
  entryAt := rfl
  instructionPrefix := List.nil_prefix
  widthLower := by decide
  widthUpper := by decide
  offsetEq := rfl
  targetPc := by
    rw [lifted_landing]
    with_unfolding_all rfl
  registers := by
    constructor
    · intro i within id bound
      change i < 3 at within
      rcases i with _ | _ | _ | i
      · cases bound
      · cases bound
      · cases bound
      · omega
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
      · cases bound
      · cases bound
      · cases bound
      · omega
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
  registerWidth := ⟨rfl, by change 5 ≤ U32.max; scalar_tac⟩
  handlers := ⟨.cons ⟨rfl, by with_unfolding_all rfl, rfl⟩ .nil, rfl, rfl⟩
  contextOrigin := fun _ h => nomatch h

/-- The caught exception arrives at the handler's label; the source passes it. -/
theorem handler_label (value : FullVal) (extra : Nat) :
    ContinuingSite runtime raw Stage.lifted.code (core atomVector) (beamCaught value extra)
      (ssaCaught .lifted value extra) (some 0) :=
  .landingLabel ⟨sourceHandler, Stage.lifted.callEdge.handler, badarith, rfl, rfl, rfl, .inl rfl, rfl, rfl⟩ rfl rfl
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
