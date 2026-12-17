import BeamcProofs.Top.LiftHopF0FuncInfo
import BeamcProofs.Top.LiftB0Heap
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Top.LiftB0Literal
import BeamcProofs.Top.LiftB0Tuples
import BeamcProofs.Top.LiftB0Tuple
import BeamcProofs.Top.LiftAdmitSource

/-! **The `placed` field of the admission table (C3 design 12-15, Level 0, D r1).** At a frame
placement whose bytecode is an admitted instruction, the pair is a continuing site when the source
continues and a stop site when it does not (`PlacedOutcome`). The site depends on what the lifter
emits for the opcode, not only on the source kind it lowers to (`move` and `test_heap` both lower
to `exec`), so the field is per opcode. Each case is the opcode's existing site lemma (continue)
and its arm of the old `STOPS-F0` split (stop). -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- What a placed admitted instruction gives the hop: a continuing site if the source continues,
a stop site if it does not. -/
def PlacedOutcome {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World) : Prop :=
  (∀ events s', LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width) ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s))

/-- The named inputs the placed cases draw on (assembled in `LiftHopF0Closed`). -/
structure PlacedInputs : Prop where
  inputs : F0Inputs
  consts : ConstInputs
  bridge : PlacementDecodesF0
  jumps : JumpPlacedF0
  funcInfo : FuncInfoStopF0

/-- **The `placed` field**: a frame placement at an instruction of `spec`'s opcode and shape, on a
reachable agreeing pair of an admitted program from a handler-free entry, is a continuing site or
a stop site. -/
def PlacedOk (spec : LiftAdmit.OpSpec) : Prop :=
  PlacedInputs →
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    ∀ (s t : State World), ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    ∀ (site : FramePlacement core s.frame t.frame) (ins : beam.BeamInstr)
      (first : LiftGuard.SourceInstruction) (rest : List LiftGuard.SourceInstruction)
      (instruction : LiftGuard.SourceInstruction),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val = spec.opcode → spec.shape ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) →
    SourceImage real s.frame.point first instruction →
    folded.fetch s.frame.point = some instruction →
    PlacedOutcome runtime core lifted folded s t

set_option hygiene false in
/-- Open a `placed` case: the reference lowering `ref` of `ins`, `op` its opcode's value, the
handler-free state (`clear`, `stackClear`) and safety (`notStuck`). -/
local macro "placed_start " mem:term : tactic => `(tactic| (
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught empty
    safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  simp only [LiftAdmit.specLabel, LiftAdmit.specFuncInfo, LiftAdmit.specIntCodeEnd, LiftAdmit.specCall,
    LiftAdmit.specCallLast, LiftAdmit.specCallOnly, LiftAdmit.specReturn, LiftAdmit.specMove,
    LiftAdmit.specCallExtOnly, LiftAdmit.specLine, LiftAdmit.specTestHeap, LiftAdmit.specTupleGet,
    LiftAdmit.specGetHd, LiftAdmit.specGetTl, LiftAdmit.specTupleMake] at op shape
  obtain ⟨is, ref, pieces⟩ := f0_lowered_reference (List.mem_map.mpr ⟨_, $mem, op.symm⟩) lowered
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  have notStuck := safe_not_stuck safe reached))

/-- `move`: the register or constant move site; a `move` never stops (it continues or is stuck). -/
theorem placed_move : PlacedOk LiftAdmit.specMove := by
  placed_start LiftAdmit.mem_move
  obtain ⟨a, b, src, dst, args, srcOk, dstOk, rfl⟩ := lowered_move op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have isMove := image_move image
  subst isMove
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · have family : instrFamily (.reference (.exec .move [src] [dst])) = .arith := by
      simp [instrFamily, primFamily]
    have f0src : LiftF0Rows.F0Src a := shape.1 a (by simp [args])
    by_cases register : ∃ r, a = .XReg r
    · obtain ⟨r, rfl⟩ := register
      exact move_register_f0 pi.inputs pi.bridge setting allowed site fetched family moves found op args srcOk
        dstOk lowered rfl
    · by_cases literal : ∃ i, a = .LiteralRef i
      · obtain ⟨i, rfl⟩ := literal
        exact LiftB0Literal.move_literal_ref_f0 pi.inputs pi.consts setting allowed tailBif.recordFree site
          fetched found op args srcOk dstOk lowered rfl
      · exact move_literal_f0 pi.inputs pi.consts setting allowed site fetched family moves found op args f0src
          (fun r same => register ⟨r, same⟩) (fun i same => literal ⟨i, same⟩) srcOk dstOk lowered rfl
  · -- a `move` continues or is stuck
    exfalso
    cases r : FullBeam.Src.read s.frame.regs src with
    | none =>
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r] at hstep
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r] at hstep
    | some v =>
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r, Prim.eval] at hstep
        split at hstep <;> simp_all
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r, Prim.eval] at hstep
        split at hstep <;> simp_all

/-- `test_heap`: the GC safepoint site (`LiftB0Heap.testHeap_site`); it never stops. -/
theorem placed_testHeap : PlacedOk LiftAdmit.specTestHeap := by
  placed_start LiftAdmit.mem_testHeap
  obtain ⟨heap, live, w, args, need, rfl⟩ := lowered_test_heap op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [LiftHopGeneric.image_gcSafepoint image] at fetched
  refine ⟨fun events s' _ => ?_, fun noNext => ?_⟩
  · have opcode16 : ins.opcode = 16#u16 := UScalar.eq_of_val_eq (by simpa using op)
    obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    exact LiftB0Heap.testHeap_site site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 args need
      fetched stopAt within offset
  · -- the GC safepoint continues
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]

/-- `return`: the return site (`return_f0`); on an empty stack it stops (`StopSite.return_exit`). -/
theorem placed_return : PlacedOk LiftAdmit.specReturn := by
  placed_start LiftAdmit.mem_return
  obtain ⟨_, rfl⟩ := lowered_return op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_ret image] at fetched
  refine ⟨fun events s' step => return_f0 pi.inputs setting site fetched step found op, fun noNext => ?_⟩
  have opcode16 : ins.opcode = 19#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨id, binding, targetAt⟩ := return_target site setting.links (pi.inputs.uniqueIds core real)
    (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 stopAt within
    dispatch
  have wide := pi.inputs.wide runtime core real lifted folded s.frame t.frame setting site
  cases read : s.frame.regs 0 with
  | none =>
    exact (notStuck (by
      rw [LiftGuard.source_fetch_reference runtime folded s fetched]
      simp [FullBeam.exec, FullBeam.Src.read, read])).elim
  | some value =>
    cases stack : s.stack with
    | cons caller callers =>
      exfalso
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at hstep
        split at hstep <;> simp_all
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at hstep
        split at hstep <;> simp_all
    | nil =>
      have targetRead : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value :=
        (site.registers.1 0 (by omega) id binding).symm.trans read
      obtain ⟨ran, stopped⟩ := LiftReverse.StopSite.return_exit agree
        (LiftBranchTrace.Prefix.refl runtime lifted t) fetched (by simpa [FullBeam.Src.read] using read)
        targetAt targetRead stack
      rw [ran]
      exact stopped

set_option hygiene false in
/-- A jump-shaped source step (`jump`, a step `simp` reduces to `next`) neither finishes nor
blocks: the stop branch of `label` / `int_code_end` / `line`. -/
local macro "jump_never_stops" : tactic => `(tactic| (
  exfalso
  cases hstep : LiftGuard.sourceStep runtime folded s with
  | next e s' => exact noNext e s' hstep
  | stuck => exact notStuck hstep
  | done e fin =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all
  | blocked e s' =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all))

set_option hygiene false in
/-- The common body of the three inert opcodes: the jump site (`JumpPlacedF0`) or no stop. -/
local macro "jump_case" : tactic => `(tactic| (
  have isJump : ins.opcode.val ∈ [1, 3, 153] := by simp [op]
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain rfl := sourceImage_jump image
  refine ⟨fun _ _ _ => pi.jumps runtime core real lifted folded s t ins setting allowed tailBif.codeFits site
    found isJump fetched agree, fun noNext => ?_⟩
  jump_never_stops))

/-- `label`: the jump site; it never stops. -/
theorem placed_label : PlacedOk LiftAdmit.specLabel := by
  placed_start LiftAdmit.mem_label
  obtain rfl := lowered_label (.inl op) ref
  jump_case

/-- `int_code_end`: the jump site; it never stops. -/
theorem placed_intCodeEnd : PlacedOk LiftAdmit.specIntCodeEnd := by
  placed_start LiftAdmit.mem_intCodeEnd
  obtain rfl := lowered_label (.inr (.inl op)) ref
  jump_case

/-- `line`: the jump site; it never stops. -/
theorem placed_line : PlacedOk LiftAdmit.specLine := by
  placed_start LiftAdmit.mem_line
  obtain rfl := lowered_label (.inr (.inr op)) ref
  jump_case

/-- `func_info`: the `function_clause` raise never continues on a handler-free state; it stops
(`FuncInfoStopF0`). -/
theorem placed_funcInfo : PlacedOk LiftAdmit.specFuncInfo := by
  placed_start LiftAdmit.mem_funcInfo
  obtain rfl := lowered_func_info op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_self (.inr (.inl ⟨_, _, _, rfl⟩)) image] at fetched
  refine ⟨fun events s' step => ?_, fun _ => pi.funcInfo runtime core real lifted folded s t ins setting allowed
    site found op fetched clear stackClear agree⟩
  have beam : LiftGuard.sourceStep runtime folded s = s.raise ⟨.error, .atom atomFunctionClause, .nil⟩ := by
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp [FullBeam.exec, FullBeam.Src.read]
  rw [beam] at step
  exact (raise_exits clear stackClear step).elim

set_option hygiene false in
/-- A local call enters the callee or is stuck: it never stops. -/
local macro "call_never_stops" : tactic => `(tactic| (
  exfalso
  cases hstep : LiftGuard.sourceStep runtime folded s with
  | next e s' => exact noNext e s' hstep
  | stuck => exact notStuck hstep
  | done e fin =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp only [FullBeam.exec] at hstep
    split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep
  | blocked e s' =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp only [FullBeam.exec] at hstep
    split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep))

/-- `call`: the local call site (`LocalCallSiteF0`); it never stops. -/
theorem placed_call : PlacedOk LiftAdmit.specCall := by
  placed_start LiftAdmit.mem_call
  obtain ⟨n, lab, spc, args, decoded, byte, rfl⟩ := lowered_call_nontail op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callLocal image] at fetched
  refine ⟨fun events s' step => pi.inputs.localCall runtime core real lifted folded entry s t s' events site ins n
    lab spc setting allowed tailBif.codeFits noHandlers uncaught empty reached found op args decoded byte lowered
    fetched step, fun noNext => ?_⟩
  call_never_stops

/-- `call_last`: the local tail call site; it never stops. -/
theorem placed_callLast : PlacedOk LiftAdmit.specCallLast := by
  placed_start LiftAdmit.mem_callLast
  obtain ⟨n, lab, spc, args, decoded, byte, rfl⟩ := lowered_call_local (.inl op) ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callLocal image] at fetched
  refine ⟨fun events s' step => local_tail_f0 pi.inputs setting allowed tailBif.codeFits site found (.inl op)
    args decoded byte fetched step, fun noNext => ?_⟩
  call_never_stops

/-- `call_only`: the local tail call site; it never stops. -/
theorem placed_callOnly : PlacedOk LiftAdmit.specCallOnly := by
  placed_start LiftAdmit.mem_callOnly
  obtain ⟨n, lab, spc, args, decoded, byte, rfl⟩ := lowered_call_local (.inr op) ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callLocal image] at fetched
  refine ⟨fun events s' step => local_tail_f0 pi.inputs setting allowed tailBif.codeFits site found (.inr op)
    args decoded byte fetched step, fun noNext => ?_⟩
  call_never_stops

/-- `call_ext_only`: the imported tail call site (`call_ext_f0`); it stops when a builtin returns to
an empty stack or raises, or the import is undefined. -/
theorem placed_callExtOnly : PlacedOk LiftAdmit.specCallExtOnly := by
  placed_start LiftAdmit.mem_callExtOnly
  obtain ⟨n, i, m, f, args, imports, byte, rfl⟩ := lowered_call_ext_only op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callExt image] at fetched
  refine ⟨fun events s' step => call_ext_f0 pi.inputs setting allowed tailBif site
    (applyCallees_of_noApply setting noApply entry) reached agree found op args imports byte fetched clear stackClear
    step, fun noNext => ?_⟩
  have inputs := pi.inputs
  have fetchedAt := fetched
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

set_option hygiene false in
/-- The stop branch of a one-row read (`get_tuple_element`, `get_hd`, `get_tl`): its `exec` neither
finishes nor blocks (a wrong-typed source is malformed, so stuck, which safety excludes). -/
local macro "read_never_stops " src:term : tactic => `(tactic| (
  exfalso
  cases r : FullBeam.Src.read s.frame.regs $src with
  | none =>
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec, r] at hstep
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec, r] at hstep
  | some v =>
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases v <;> simp [FullBeam.exec, r, Prim.eval] at hstep
      all_goals (try (repeat' split at hstep))
      all_goals (try (rename_i hm; split at hm <;> simp_all))
      all_goals simp_all
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases v <;> simp [FullBeam.exec, r, Prim.eval] at hstep
      all_goals (try (repeat' split at hstep))
      all_goals (try (rename_i hm; split at hm <;> simp_all))
      all_goals simp_all))

/-- `get_tuple_element`: the tuple projection site (`LiftB0Tuples.tuple_element_site`); it never
stops. -/
theorem placed_tupleGet : PlacedOk LiftAdmit.specTupleGet := by
  placed_start LiftAdmit.mem_tupleGet
  obtain ⟨r, o, d, args, small⟩ := shape
  obtain ⟨a, o', b, src, dst, args', srcOk, dstOk, rfl⟩ := lowered_tuple_get op ref
  obtain ⟨d', rfl, dSmall, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩ := register_dst dstOk
  rotate_left
  · simp [args] at args'
  · simp [args] at args'
  rw [args] at args'
  simp only [List.cons.injEq, beam.BeamArg.XReg.injEq, beam.BeamArg.Unsigned.injEq, and_true] at args'
  obtain ⟨rfl, rfl, rfl⟩ := args'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have adm : LiftAdmitKinds.AdmittedSource (.reference (.exec (.tupleGet o.val) [src] [d.val])) :=
    .exec _ _ _ _ (.tupleGet _) .noFail
  obtain rfl := adm.sourceImage image
  have srcEq : src = .reg r.val := by
    simp only [Frontend.Context.src, Frontend.source, Frontend.register] at srcOk
    split at srcOk <;> simp_all [Frontend.immediate]
  subst srcEq
  have opcode16 : ins.opcode = 66#u16 := UScalar.eq_of_val_eq (by simpa using op)
  refine ⟨fun events s' step => ?_, fun noNext => by read_never_stops (.reg r.val)⟩
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
  have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
  refine ⟨none, .placed site ?_⟩
  exact LiftB0Tuples.tuple_element_site (dst := .x d) site setting.links (pi.inputs.uniqueIds core real)
    (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 args small
    fetched step (regs (.XReg r) (by simp [args])) (regs (.XReg d) (by simp [args]))
    ⟨Or.inl dSmall, by omega⟩ stopAt within offset
    (pi.consts.valuesFit runtime core real lifted folded s.frame t.frame setting site)

/-- `get_hd` / `get_tl`: the list projection site (`LiftB0Tuples.cons_element_site`); it never
stops. -/
theorem placed_consGet (head : Bool) :
    PlacedOk ⟨if head then 162 else 163, LiftAdmit.consGetShape⟩ := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught empty
    safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  have mem : (⟨if head then 162 else 163, LiftAdmit.consGetShape⟩ : LiftAdmit.OpSpec) ∈ LiftAdmit.admittedSpecs := by
    cases head
    · exact LiftAdmit.mem_getTl
    · exact LiftAdmit.mem_getHd
  obtain ⟨is, ref, pieces⟩ := f0_lowered_reference (List.mem_map.mpr ⟨_, mem, op.symm⟩) lowered
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  have notStuck := safe_not_stuck safe reached
  obtain ⟨r, d, args⟩ := shape
  obtain ⟨a, b, src, dst, args', srcOk, dstOk, rfl⟩ := lowered_cons_get head op ref
  obtain ⟨d', rfl, dSmall, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩ := register_dst dstOk
  rotate_left
  · simp [args] at args'
  · simp [args] at args'
  rw [args] at args'
  simp only [List.cons.injEq, beam.BeamArg.XReg.injEq, and_true] at args'
  obtain ⟨rfl, rfl⟩ := args'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have adm : LiftAdmitKinds.AdmittedSource
      (.reference (.exec (if head then .consHead else .consTail) [src] [d.val])) := by
    cases head
    · exact .exec _ _ _ _ .consTail .noFail
    · exact .exec _ _ _ _ .consHead .noFail
  obtain rfl := adm.sourceImage image
  have srcEq : src = .reg r.val := by
    simp only [Frontend.Context.src, Frontend.source, Frontend.register] at srcOk
    split at srcOk <;> simp_all [Frontend.immediate]
  subst srcEq
  have opcode16 : ins.opcode = (if head then 162#u16 else 163#u16) := by
    cases head <;> exact UScalar.eq_of_val_eq (by simpa using op)
  refine ⟨fun events s' step => ?_, fun noNext => ?_⟩
  · obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; cases head <;> with_unfolding_all decide)
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    refine ⟨none, .placed site ?_⟩
    exact LiftB0Tuples.cons_element_site (dst := .x d) site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 args
      fetched step (regs (.XReg r) (by simp [args])) (regs (.XReg d) (by simp [args]))
      ⟨Or.inl dSmall, by omega⟩ stopAt within offset
      (pi.consts.valuesFit runtime core real lifted folded s.frame t.frame setting site)
  · cases head <;> simp only [Bool.false_eq_true, ↓reduceIte] at fetched <;> read_never_stops (.reg r.val)

/-- `put_tuple2`: the tuple build site (`LiftB0Tuple.put_tuple2_site`); it never stops. -/
theorem placed_tupleMake : PlacedOk LiftAdmit.specTupleMake := by
  placed_start LiftAdmit.mem_tupleMake
  obtain ⟨d, items, args, elems⟩ := shape
  obtain ⟨b, items', srcs, dst, args', decoded, dstOk, rfl⟩ := lowered_make_tuple op ref
  obtain ⟨d', rfl, dSmall, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩ := register_dst dstOk
  rotate_left
  · simp [args] at args'
  · simp [args] at args'
  rw [args] at args'
  simp only [List.cons.injEq, beam.BeamArg.XReg.injEq, beam.BeamArg.List.injEq, and_true] at args'
  obtain ⟨rfl, rfl⟩ := args'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have adm : LiftAdmitKinds.AdmittedSource (.reference (.exec .makeTuple srcs [d.val])) :=
    .exec _ _ _ _ .makeTuple .noFail
  obtain rfl := adm.sourceImage image
  have opcode16 : ins.opcode = 164#u16 := UScalar.eq_of_val_eq (by simpa using op)
  refine ⟨fun events s' step => ?_, fun noNext => ?_⟩
  · obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have itemsIn : ∀ a ∈ items.val, LiftReadPrefix.ArgInRange site.state a := by
      intro a mem
      have h := regs (.List items) (by simp [args]) a mem
      cases a <;> first | exact h | trivial
    refine ⟨none, .placed site ?_⟩
    exact LiftB0Tuple.put_tuple2_site (dst := .x d) site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) agree step found op args
      decoded fetched itemsIn
      ⟨pi.consts.atoms runtime core real lifted folded s.frame t.frame setting site,
        tailBif.literals runtime lifted folded s.frame t.frame setting site, site.lifted.pushed⟩
      (regs (.XReg d) (by simp [args])) dSmall
      (tailBif.xNarrow runtime lifted folded s.frame t.frame setting site) stopAt within offset
  · exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases r : srcs.mapM (FullBeam.Src.read s.frame.regs) <;> simp [FullBeam.exec, r, Prim.eval] at hstep
      all_goals (try (repeat' split at hstep))
      all_goals simp_all
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases r : srcs.mapM (FullBeam.Src.read s.frame.regs) <;> simp [FullBeam.exec, r, Prim.eval] at hstep
      all_goals (try (repeat' split at hstep))
      all_goals simp_all

/-- **The `placed` field of every entry.** -/
theorem placed_all : ∀ spec ∈ LiftAdmit.admittedSpecs, PlacedOk spec :=
  LiftAdmit.forall_spec placed_label placed_funcInfo placed_intCodeEnd placed_call placed_callLast
    placed_callOnly placed_return placed_move placed_callExtOnly placed_line placed_testHeap placed_tupleGet
    (placed_consGet true) (placed_consGet false) placed_tupleMake

/-- **A placed admitted state** continues as a site or stops as a stop site. -/
theorem placed_outcome (pi : PlacedInputs) {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry : State World} (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (noApply : F0NoApply real) (tailBif : F0TailBif real) (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none)
    (empty : entry.stack = []) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    {s t : State World} (reached : ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (agree : StatesAgree core lifted s t) (site : FramePlacement core s.frame t.frame)
    {instruction : LiftGuard.SourceInstruction} (fetched : folded.fetch s.frame.point = some instruction) :
    PlacedOutcome runtime core lifted folded s t := by
  obtain ⟨ins, first, rest, found, lowered, image⟩ :=
    pi.bridge runtime core real lifted folded s t instruction setting allowed site fetched
  obtain ⟨spec, mem, op, shape, _⟩ := pi.inputs.placed runtime core real lifted folded s.frame t.frame ins setting
    allowed site found
  exact placed_all spec mem pi runtime core real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched

/-- **Every family's sites on admitted programs** (`FamilySitesF0`), from the `placed` field: a
placement is `placed_outcome`'s continuing site, a pending block label is `ContinuingSite.blockLabel`. -/
theorem familySitesF0_of_placed (pi : PlacedInputs) (placedOrLabel : F0PlacedOrLabel) :
    ∀ fam, FamilySitesF0 fam := by
  intro fam _ pending World runtime core _ real lifted folded entry linkedEntry setting allowed noApply tailBif
    _codeFits noHandlers uncaught empty safe entryAgree s t s' events instruction reached _ fetched _ agree step
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
      empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    exact (placed_outcome pi setting allowed noApply tailBif noHandlers uncaught empty safe reached agree site fetched).1
      events s' step
  · exact ⟨some 0, .blockLabel label (pending runtime core real lifted folded s t setting allowed label)⟩

/-- **`STOPS-F0`**, from the `placed` field: a placement is `placed_outcome`'s stop site, and a
pending block label fetches a jump, which never stops. -/
theorem stopsF0_of_placed (pi : PlacedInputs) (placedOrLabel : F0PlacedOrLabel) : StopsF0 := by
  intro World runtime core _inst real lifted folded entry linkedEntry setting allowed noApply tailBif noHandlers
    uncaught empty safe entryAgree s t reached _targetReached agree noNext
  have notStuck := safe_not_stuck safe reached
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    cases fetchedAt : folded.fetch s.frame.point with
    | none => exact (notStuck (stuck_of_fetch_none fetchedAt)).elim
    | some instruction =>
      exact (placed_outcome pi setting allowed noApply tailBif noHandlers uncaught empty safe reached agree site
        fetchedAt).2 noNext
  · -- a pending block label fetches a jump, which continues
    have fetched := pendingDecodesF0 runtime core real lifted folded s t setting allowed label
    jump_never_stops

end BeamcProofs.Top.LiftF0Sites
