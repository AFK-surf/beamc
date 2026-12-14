import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

/-! **`STOPS-F0` (Front C, G5).** A reachable agreeing pair of an F0 program whose source does not
continue is a stop site. From a handler-free entry the pair is a frame placement or a pending
block label (`F0PlacedOrLabel`); a pending label and the placed `label` / `line` / `int_code_end`
and `move` always continue or get stuck, and safety rules out stuck. What stops is a main-frame
`return`, a tail `call_ext_only` to a builtin that returns to an empty stack, raises, or an
undefined import, and the `func_info` raise (`FuncInfoStopF0`, proved in `Top/LiftHopF0FuncInfo.lean`). The target sides come from C3's placed-dispatch
lemmas (`return_target`, `call_ext_only_closes`, `closed_target`) and the stop lemmas of
`LiftStopSites`. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

/-- A safe start never reaches a stuck state. -/
theorem safe_not_stuck {step : State World → TracedStep (State World)} {entry s : State World}
    (safe : SafeFrom step entry) (reached : ProgramSimulation.Reachable step entry s) :
    step s ≠ .stuck := by
  obtain ⟨trace, steps⟩ := reached
  have segment : ∃ n, BeamcProofs.Opt.FullPassSound.Segment step entry n trace s := by
    clear safe
    induction steps with
    | refl => exact ⟨0, .nil _⟩
    | next first _ ih =>
      obtain ⟨n, rest⟩ := ih
      exact ⟨n + 1, .cons first rest⟩
  obtain ⟨n, segment⟩ := segment
  exact safe n trace s segment.resume

/-- A source with no instruction at the frame's point is stuck. -/
theorem stuck_of_fetch_none {runtime : Runtime World} {p : LiftGuard.SourceProgram} {s : State World}
    (none : p.fetch s.frame.point = none) : LiftGuard.sourceStep runtime p s = .stuck := by
  cases p with
  | reference old =>
    simp only [LiftGuard.SourceProgram.fetch, Option.map_eq_none_iff] at none
    simp [LiftGuard.sourceStep, FullBeam.step, State.currentModule, none]
  | extended tables code =>
    simp only [LiftGuard.SourceProgram.fetch] at none
    simp [LiftGuard.sourceStep, State.currentModule, none]

/-- A prepended step continues exactly when the step does. -/
theorem prepend_stuck {α : Type} {x : TracedStep α} {tr : Trace} (h : x.prepend tr = .stuck) :
    x = .stuck := by
  cases x <;> simp [TracedStep.prepend] at h ⊢

/-- **The `func_info` stop (Front C; proved by `funcInfoStopF0`, `Top/LiftHopF0FuncInfo.lean`).** A placement at the `func_info` (2) of an F0
program, on a handler-free state, is a stop site: the source raises `function_clause`, the
target runs the lifted constant row and throws it. -/
def FuncInfoStopF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (s t : State World) (ins : beam.BeamInstr),
    Setting runtime core real lifted folded → F0Only real →
    (site : FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 2 →
    folded.fetch s.frame.point =
      some (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))) →
    s.frame.handlers = [] → (∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []) →
    StatesAgree core lifted s t →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-- The image of `jump`, `raise` and `move` is itself. -/
theorem image_self {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {ins : FullBeam.Instr} {instruction : LiftGuard.SourceInstruction}
    (shape : (∃ pc, ins = .jump pc) ∨ (∃ c r tr, ins = .raise c r tr) ∨ (∃ src dst, ins = .exec .move [src] [dst]))
    (image : SourceImage real point (.reference ins) instruction) :
    instruction = .reference ins := by
  rw [image]
  rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords,
      LiftSourceNames.canonicalPrimitive]

/-- **`STOPS-F0`**, over `F0Inputs`, `F0PlacedOrLabel` and the `func_info` stop. -/
theorem stopsF0_of (inputs : F0Inputs) (placedOrLabel : F0PlacedOrLabel) (funcInfo : FuncInfoStopF0) :
    StopsF0 := by
  intro World runtime core _inst real lifted folded entry linkedEntry setting allowed noApply tailBif noHandlers uncaught
    empty safe entryAgree s t reached _targetReached agree noNext
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  have notStuck := safe_not_stuck safe reached
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    cases fetchedAt : folded.fetch s.frame.point with
    | none => exact (notStuck (stuck_of_fetch_none fetchedAt)).elim
    | some instruction =>
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodesF0 runtime core real lifted folded s t instruction setting allowed site fetchedAt
    have f0 := f0Placed runtime core real lifted folded s.frame t.frame ins setting allowed site found
    rcases f0_lowered f0 lowered with ⟨_, shape⟩ | ⟨op, shape⟩ | ⟨op, _, shape⟩ |
        ⟨_, a, b, src, dst, _, _, _, shape⟩ | ⟨op, n, i, m, f, args, imports, byte, shape⟩ |
        ⟨op, n, lab, spc, args, decoded, byte, shape⟩ | ⟨op, n, lab, spc, args, decoded, byte, shape⟩ |
        ⟨_, _, _, w, _, _, shape⟩
    rotate_right
    · -- test_heap: the GC safepoint continues
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [LiftHopGeneric.image_gcSafepoint image] at fetchedAt
      exfalso
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp [FullBeam.exec] at hstep
        repeat' split at hstep
        all_goals simp_all [Prim.eval]
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp [FullBeam.exec] at hstep
        repeat' split at hstep
        all_goals simp_all [Prim.eval]
    rotate_right 2
    rotate_left
    · -- call: the source enters the callee or is stuck
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_callLocal image] at fetchedAt
      exfalso
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp only [FullBeam.exec] at hstep
        split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp only [FullBeam.exec] at hstep
        split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep
    rotate_right
    · -- call_last / call_only: the source enters the callee or is stuck
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_callLocal image] at fetchedAt
      exfalso
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp only [FullBeam.exec] at hstep
        split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp only [FullBeam.exec] at hstep
        split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep
    · -- label / int_code_end / line: a jump continues
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_self (.inl ⟨_, rfl⟩) image] at fetchedAt
      exfalso
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
        simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all
    · -- func_info
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_self (.inr (.inl ⟨_, _, _, rfl⟩)) image] at fetchedAt
      exact funcInfo runtime core real lifted folded s t ins setting allowed site found op fetchedAt clear
        stackClear agree
    · -- return
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_ret image] at fetchedAt
      have opcode16 : ins.opcode = 19#u16 := UScalar.eq_of_val_eq (by simpa using op)
      obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
      obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
      obtain ⟨id, binding, targetAt⟩ := return_target site setting.links (inputs.uniqueIds core real)
        (inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 stopAt within
        dispatch
      have wide := inputs.wide runtime core real lifted folded s.frame t.frame setting site
      cases read : s.frame.regs 0 with
      | none =>
        exact (notStuck (by
          rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt]
          simp [FullBeam.exec, FullBeam.Src.read, read])).elim
      | some value =>
        cases stack : s.stack with
        | cons caller callers =>
          exfalso
          cases hstep : LiftGuard.sourceStep runtime folded s with
          | next e s' => exact noNext e s' hstep
          | stuck => exact notStuck hstep
          | done e fin =>
            rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
            simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at hstep <;> (try split at hstep) <;> simp_all
          | blocked e s' =>
            rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
            simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at hstep <;> (try split at hstep) <;> simp_all
        | nil =>
          have targetRead : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value :=
            (site.registers.1 0 (by omega) id binding).symm.trans read
          obtain ⟨ran, stopped⟩ := LiftReverse.StopSite.return_exit agree
            (LiftBranchTrace.Prefix.refl runtime lifted t) fetchedAt (by simpa [FullBeam.Src.read] using read)
            targetAt targetRead stack
          rw [ran]
          exact stopped
    · -- move: continues or is stuck
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_self (.inr (.inr ⟨_, _, rfl⟩)) image] at fetchedAt
      cases r : FullBeam.Src.read s.frame.regs src with
      | none =>
        exfalso
        cases hstep : LiftGuard.sourceStep runtime folded s with
        | next e s' => exact noNext e s' hstep
        | stuck => exact notStuck hstep
        | done e fin =>
          rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
          simp [FullBeam.exec, r] at hstep <;> (try split at hstep) <;> simp_all
        | blocked e s' =>
          rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
          simp [FullBeam.exec, r] at hstep <;> (try split at hstep) <;> simp_all
      | some v =>
        exfalso
        cases hstep : LiftGuard.sourceStep runtime folded s with
        | next e s' => exact noNext e s' hstep
        | stuck => exact notStuck hstep
        | done e fin =>
          rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
          simp [FullBeam.exec, r, Prim.eval] at hstep <;> (try split at hstep) <;> simp_all
        | blocked e s' =>
          rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt] at hstep
          simp [FullBeam.exec, r, Prim.eval] at hstep <;> (try split at hstep) <;> simp_all
    · -- call_ext_only
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_callExt image] at fetchedAt
      have opcode16 : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa using op)
      obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
      obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
      cases sourceRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
      | none =>
        exact (notStuck (by
          rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt]
          simp [FullBeam.exec, sourceRead])).elim
      | some values =>
      have beam := import_tail_source (runtime := runtime) fetchedAt sourceRead
      have width : values.length = n.val := by
        rw [mapM_some_length sourceRead]
        simp
      have arity := inputs.arity runtime core real lifted folded s.frame t.frame ins n i stop setting allowed site
        found op args byte stopAt within
      have sameModule : s.currentModule = t.currentModule :=
        site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
      have unique := inputs.uniqueIds core real
      have fitsRows := inputs.fits runtime core real lifted folded s.frame t.frame setting site
      have targetClear : t.frame.handlers = [] := site.handlers.2.1
      rcases inputs.importResolves runtime core real lifted folded s.frame t.frame site ins n i m f stop setting allowed
          tailBif found op args stopAt within imports byte with
        ⟨ma, fa, imported, rfl, rfl, sourceBuiltin, targetBuiltin⟩ | ⟨callee, spc, tpc, imported, resolves⟩ |
          ⟨ma, fa, imported, -, -⟩
      rotate_left
      · -- a function of the program: the source enters it, so it continues
        exfalso
        obtain ⟨_, _, sourceExport, _⟩ := resolves
        rw [← width] at sourceExport
        cases hstep : LiftGuard.sourceStep runtime folded s with
        | next e s' => exact noNext e s' hstep
        | stuck =>
          rw [beam] at hstep
          simp [invokeExport, sourceExport, enterCall, TracedStep.prepend] at hstep
        | done e fin =>
          rw [beam] at hstep
          simp [invokeExport, sourceExport, enterCall, TracedStep.prepend] at hstep
        | blocked e s' =>
          rw [beam] at hstep
          simp [invokeExport, sourceExport, enterCall, TracedStep.prepend] at hstep
      · -- `apply`: the row would end in `TailCallApply`, which the narrow build has none of
        exfalso
        obtain ⟨_, _, _, _, finished, closedAt⟩ := LiftF0Import.call_ext_only_closes_apply found opcode16 args
          imported dispatch site.active site.prefixAt
        obtain ⟨fn, fnMem, rowMem⟩ := LiftF0Import.row_mem site
        exact tailBif.noTailApply fn fnMem site.row rowMem _ _ _
          (LiftF0Import.row_term_of_closed site fitsRows stopAt within dispatch finished closedAt (fun _ => rfl))
      have exports : (folded.tables.exports ma.val fa.val n.val = .builtin ∧
          lifted.tables.exports ma.val fa.val n.val = .builtin) ∨
          (folded.tables.exports ma.val fa.val n.val = .undefined ∧
            lifted.tables.exports ma.val fa.val n.val = .undefined) := .inl ⟨sourceBuiltin, targetBuiltin⟩
      obtain ⟨ids, readArgs, finished, closedAt⟩ := call_ext_only_closes found opcode16 args imported
        (fun _ _ => nofun) dispatch site.active site.prefixAt
      obtain ⟨tail, lowered, targetAt⟩ :=
        closed_target site setting.links unique fitsRows stopAt within dispatch finished closedAt (fun _ => rfl)
      have tailShape : tail = .reference (.control
          (.callImport ma.val fa.val (ids.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)) := by
        simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at lowered
        exact lowered.symm
      rw [tailShape] at targetAt
      have targetRead := (LiftReachableFrames.collected_reads (LiftReachableFrames.collected_args readArgs)
        site.registers byte arity).trans sourceRead
      rcases exports with ⟨sourceBuiltin, targetBuiltin⟩ | ⟨sourceUndefined, targetUndefined⟩
      · rw [← width] at sourceBuiltin targetBuiltin
        cases invoked : runtime.bifStep s.process.world s.currentModule ma.val fa.val values with
        | mk outcome rest =>
          obtain ⟨world, trace⟩ := rest
          cases outcome with
          | returned value =>
            cases stack : s.stack with
            | nil =>
              exact LiftReverse.StopSite.import_tail_return fetchedAt sourceRead targetAt targetRead
                sourceBuiltin targetBuiltin invoked agree sameModule stack
            | cons caller callers =>
              exfalso
              have callResult : runtime.callBif (s.charge runtime 1).2.process (s.charge runtime 1).2.currentModule
                  ma.val fa.val values =
                  (.returned value, { (s.charge runtime 1).2.process with world }, trace) := by
                have w : (s.charge runtime 1).2.process.world = s.process.world := by
                  simp only [State.charge]
                have cm : (s.charge runtime 1).2.currentModule = s.currentModule := by
                  simp only [State.charge, State.currentModule]
                apply Runtime.callBif_of_bifStep
                rw [w, cm]; exact invoked
              have chargedStack : (s.charge runtime 1).2.stack = s.stack := by
                simp only [State.charge]
              exfalso
              cases hstep : LiftGuard.sourceStep runtime folded s with
              | next e s' => exact noNext e s' hstep
              | stuck => exact notStuck hstep
              | done e fin =>
                rw [beam] at hstep
                cases writes : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] <;>
                  simp [invokeExport, sourceBuiltin, callResult, returnCall, returnValue, returnValues, chargedStack,
                    stack, writes, TracedStep.prepend] at hstep
              | blocked e s' =>
                rw [beam] at hstep
                cases writes : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] <;>
                  simp [invokeExport, sourceBuiltin, callResult, returnCall, returnValue, returnValues, chargedStack,
                    stack, writes, TracedStep.prepend] at hstep
          | raised exc =>
            obtain ⟨events, final, exits⟩ :=
              unwind_done { (s.charge runtime 1).2.process with world } exc s.stack s.frame clear stackClear
            exact LiftReverse.StopSite.import_tail_raise fetchedAt sourceRead targetAt targetRead
              sourceBuiltin targetBuiltin invoked agree sameModule clear targetClear exits
      · rw [← width] at sourceUndefined targetUndefined
        obtain ⟨events, final, exits⟩ :=
          unwind_done (s.charge runtime 1).2.process ⟨.error, .atom atomUndef, .nil⟩ s.stack s.frame clear
            stackClear
        exact LiftReverse.StopSite.import_tail_undefined fetchedAt sourceRead targetAt targetRead
          sourceUndefined targetUndefined agree clear targetClear exits
  · -- a pending block label fetches a jump, which continues
    have fetched := pendingDecodesF0 runtime core real lifted folded s t setting allowed label
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all

end BeamcProofs.Top.LiftF0Sites
