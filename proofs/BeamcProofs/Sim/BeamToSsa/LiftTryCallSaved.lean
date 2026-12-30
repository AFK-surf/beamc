import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission
import BeamcProofs.Sim.BeamToSsa.LiftTryCallHandler
import BeamcProofs.Sim.BeamToSsa.LiftTryCallSsa
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open LiftMixed LiftReachableFrames
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option maxHeartbeats 2500000

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 2#u32, 3#u32]

private def successorIds : Nat → alloc.vec.Vec U32
  | 0 => vec [2#u32]
  | 2 => vec [4#u32]
  | 4 => vec [3#u32]
  | _ => vec []

private theorem actual_successors (i : Nat) {row : ssa.SsaBlock} (atRow : rawRows.val[i]? = some row) :
    ssa.verify.block_succs row (alloc.vec.Vec.new U32) = ok (successorIds i) := by
  have within := (List.getElem?_eq_some_iff.mp atRow).1
  change i < 5 at within
  rcases i with _ | _ | _ | _ | _ | i
  all_goals try omega
  all_goals
    cases atRow
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

theorem reachable_body : LiftReachability.Reachable rawRows 2 :=
  .edge .entry ⟨echoRawEntry, successorIds 0, 2#u32, rfl, actual_successors 0 rfl, by simp [successorIds, vec], rfl⟩

private theorem reachable_trampoline : LiftReachability.Reachable rawRows 4 :=
  .edge reachable_body ⟨bodyEnd, successorIds 2, 4#u32, rfl, actual_successors 2 rfl,
    by simp [successorIds, vec], rfl⟩

private theorem reachable_handler : LiftReachability.Reachable rawRows 3 :=
  .edge reachable_trampoline ⟨rawRows.val[4], successorIds 4, 3#u32, rfl, actual_successors 4 rfl,
    by simp [successorIds, vec], rfl⟩

private theorem reachability (i : Nat) :
    LiftReachability.Reachable rawRows i ↔ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  constructor
  · intro reached
    induction reached with
    | entry => exact .inl rfl
    | @edge origin target _ edge ih =>
      obtain ⟨_, _, id, found, computed, member, valueAt⟩ := edge
      obtain rfl := Result.ok_injective ((actual_successors origin found).symm.trans computed)
      rcases ih with rfl | rfl | rfl | rfl
      · obtain rfl := List.mem_singleton.mp member
        exact .inr (.inl valueAt.symm)
      · obtain rfl := List.mem_singleton.mp member
        exact .inr (.inr (.inr valueAt.symm))
      · cases member
      · obtain rfl := List.mem_singleton.mp member
        exact .inr (.inr (.inl valueAt.symm))
  · rintro (rfl | rfl | rfl | rfl)
    · exact .entry
    · exact reachable_body
    · exact reachable_handler
    · exact reachable_trampoline

theorem visited_rows (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable rawRows i := by
  rw [reachability]
  rcases i with _ | _ | _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change 2#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change 3#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, visited, vec]

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallSaved (a) : LiftMixed.ProgOf (core a) := ⟨none⟩

def context : Frontend.Context :=
  (Frontend.moduleContext linkage beamModule []).get (by with_unfolding_all rfl)

private def callCursor : BeamcCore.Lift.ssa.lift.FnLift := beforeCall

/-- The protected CALL is the fifth instruction of the emitted body block. -/
private theorem call_emits : linked.emitsIn 1#usize 7#usize callCursor :=
  ⟨2#usize, afterInfo, afterBody, (beforeBody, 3#usize),
    (afterBody, 11#usize), info_schedule, body_emit, rfl,
    .emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ handler_emit rfl,
    started, body_path 0 4 (by decide), body_path 4 4 (by decide),
    body_done⟩

private def placement (value : FullVal) (extra : Nat) :
    FramePlacement (core atomVector) (sourceState value extra 5).frame (ssaBeforeCall .lifted value extra).frame where
  fn := caller
  lifted := linked
  context := context
  block := 1#usize
  bytecode := 7#usize
  state := callCursor
  base := 0
  offset := 1
  current := 2#u32
  dense := 1#u32
  original := bodyEnd
  prefixRow := { bodyStart with instrs := vec [.ConstNil 4#u32] }
  row := caller.blocks.val[1]
  entry := caller.blocks.val[0]
  visited := visited
  sameModule := by with_unfolding_all rfl
  sourcePc := by with_unfolding_all rfl
  emission := call_emits
  active := rfl
  prefixAt := rfl
  originalAt := rfl
  reachable := reachable_body
  visitedWidth := rfl
  visitedRows := visited_rows
  rank := by with_unfolding_all rfl
  sourceMod := by with_unfolding_all rfl
  functionMod := by with_unfolding_all rfl
  linked := by with_unfolding_all rfl
  rowAt := rfl
  entryAt := rfl
  instructionPrefix := ⟨_, rfl⟩
  widthLower := by decide
  widthUpper := by decide
  offsetEq := rfl
  targetPc := by with_unfolding_all rfl
  registers := by
    constructor
    · intro i within id bound
      change i < 3 at within
      rcases i with _ | _ | _ | i
      · cases bound
        with_unfolding_all rfl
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
        with_unfolding_all rfl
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
  handlers := ⟨.cons ⟨rfl, by with_unfolding_all rfl, rfl⟩ .nil, rfl, rfl, rfl⟩
  contextOrigin := fun _ h => nomatch h

open BeamcCore.Lift.ssa.lift (FnLift)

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
  exact LiftCfgSim.EmissionSteps.append (LiftCfgSim.EmissionSteps.append
    (LiftCfgSim.EmissionSteps.append (step 0 (by decide))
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
target at the linked reader. The source is placed as before the unwind, with
the handler of the caught `badarith` still open (`caughtFrame`). -/
def casePlacement (value : FullVal) (extra : Nat) :
    FramePlacement (core atomVector) (caughtFrame (sourceState value extra 9).frame sourceHandler)
      { (ssaLanding .lifted value extra).frame with caught := none } where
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
  handlers := ⟨.cons ⟨rfl, by with_unfolding_all rfl, rfl⟩ .nil, rfl, rfl, rfl⟩
  contextOrigin := fun _ h => nomatch h

/-- The handler's block after an unwind into the caller: the source stands past the label, the target at the linked
reader. The exception is gone on both sides, so the placement is the one at `try_case`. -/
private def labelPlacement (value : FullVal) (extra : Nat) (exc : Exception) :
    FramePlacement (core atomVector)
      { caughtFrame (LiftSsaExt.handlerLanding (sourceState value extra 5).frame sourceHandler [] exc)
          sourceHandler with
        point := { (LiftSsaExt.handlerLanding (sourceState value extra 5).frame sourceHandler [] exc).point with
          pc := (LiftSsaExt.handlerLanding (sourceState value extra 5).frame sourceHandler [] exc).point.pc + 1 } }
      ⟨⟨31, 5⟩, (ssaBeforeCall .lifted value extra).frame.regs.write 3 value, [], none⟩ := by
  with_unfolding_all exact casePlacement value extra

/-- The exception edge of the protected call meets the caller's `try`: its trampoline leads to the handler's label. -/
private theorem handler_meets (value : FullVal) (extra : Nat) :
    HandlersMeet (core atomVector) Stage.lifted.code sourceHandler [] Stage.lifted.callEdge.handler
      (sourceState value extra 5).frame (ssaBeforeCall .lifted value extra).frame := by
  refine ⟨rfl, fun exc => ⟨fun _ => ⟨⟨⟨31, 5⟩, (ssaBeforeCall .lifted value extra).frame.regs.write 3 value, [],
    some (Stage.lifted.callEdge.handler, exc)⟩, ?_, ?_⟩, fun isCatch => ?_⟩⟩
  · exact LandingPrefix.jump (by with_unfolding_all rfl) (by with_unfolding_all rfl) (LandingPrefix.done _)
  · exact ⟨labelPlacement value extra exc, 11#usize, _, by with_unfolding_all rfl, by with_unfolding_all rfl,
      by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · exact nomatch (show HandlerKind.tryHandler = .catchHandler from isCatch)

private theorem call_row : raw.fetch ⟨31, 7⟩ = some (.reference (.callLocal 18 [.reg 0] (.keep 0))) := by
  with_unfolding_all rfl

private theorem landing_target : LiftSsaExt.exceptionTarget caller 0 3#u32 = some Stage.lifted.callEdge := by
  with_unfolding_all rfl

private def call_cursor (value : FullVal) (extra : Nat) :
    DirectCallCursor raw Stage.lifted.code (s := sourceState value extra 5) (t := ssaBeforeCall .lifted value extra)
      (placement value extra) where
  external := external
  funIndex := none
  projected := code_projected .lifted
  boxed := by
    intro id f row
    rcases List.mem_cons.mp (List.mem_of_getElem? row) with rfl | member
    · exact ⟨rfl, rfl⟩
    · rw [List.mem_singleton.mp member]
      exact ⟨rfl, rfl⟩
  uniqueFunctionIds := by change [0, 1].Nodup; decide
  labels := by
    intro _ _ f _ _ row
    rcases List.mem_cons.mp (List.mem_of_getElem? row) with rfl | member
    · rfl
    · rw [List.mem_singleton.mp member]
      rfl
  fits := by change rawRows.val.length < _; with_unfolding_all decide
  valuesFit := by change 5 + 1 < 2 ^ 32; decide
  ins := call
  arity := 1#u64
  label := 5#u32
  operation := .callLocal 18 [.reg 0] (.keep 0)
  bytecode := rfl
  opcode := rfl
  shape := rfl
  decoded := by with_unfolding_all rfl
  sourceAt := call_row
  resumePc := by with_unfolding_all rfl
  stop := 11#usize
  stopAt := rfl
  within := by change 7#usize < 11#usize; decide
  xBank := ⟨by change 0 < 3; decide, by change 1 ≤ 3; decide⟩
  uncaught := rfl
  landing := by
    intro handler outer dsts id args edge target active installed found
    obtain ⟨rfl, rfl⟩ := List.cons.inj active
    have same : some (ssa.SsaInstr.CallDirect (vec [5#u32]) 1#u32 (vec [4#u32]) (some 3#u32)) =
        some (.CallDirect dsts id args (some edge)) := installed
    obtain ⟨_, _, _, edgeAt⟩ := ssa.SsaInstr.CallDirect.inj (Option.some.inj same)
    obtain rfl := Option.some.inj edgeAt
    obtain rfl := Option.some.inj (landing_target.symm.trans found)
    exact handler_meets value extra

/-- The production CALL pushes this protected caller. The same evidence makes
the call a guarded transfer whose saved frame the later unwind selects. -/
theorem saved_frames (value : FullVal) :
    SavedFramesAgree (core atomVector) Stage.lifted.code (sourceCaller value) (targetCaller .lifted value) := by
  have left := source_steps value 0 5 (by decide)
  obtain ⟨call, _, _, _, _, placed⟩ := (call_cursor value 0).placed left
  have guard := placed.guarded left (target_prefix .lifted value 0 3 (by decide))
  obtain ⟨_, _, _, pushed, frames⟩ := guard.site.match_step ⟨.nil, rfl⟩ guard.sourceStep
  rw [guard.destination frames] at pushed
  cases (List.forall₂_cons.mp pushed.saved).1 with
  | emitted agree => exact agree

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
