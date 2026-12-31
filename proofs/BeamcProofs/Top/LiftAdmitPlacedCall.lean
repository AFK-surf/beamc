import BeamcProofs.Top.LiftHopF0FrameLayout
import BeamcProofs.Top.LiftHopF0PlacedOrLabel
import BeamcProofs.Top.LiftClosureFaultStop
import BeamcProofs.Top.TailSiteReturns
import BeamcProofs.Top.FunTablesDecoded
import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftLocalClosureEntry
import BeamcProofs.Top.ExportOrigin

/-! **The continuing half of `placed` for `call_fun` (75) / `call_fun2` (178)**, its callee inputs:
a closure call the source enters is entered by the target too (`LiftB0Resolve.resolution_transfer`
on the tables of `PlacedInputs.closureTables`), and the two entered frames are a callee entry
(`calleeEntry_of_resolutions`: exported funs through `ExportEntryF0`, local closures through
`calleeEntry_local`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- Every FunT entry of a decoded module names the entry label of a `func_info` of its arity, at
most 255 (`EntryTable`). -/
theorem funTDecodedF0 : FunTDecodedF0 := by
  intro bytes m decoded fe mem
  obtain ⟨ea, table, _, entries⟩ := DecodeProj.funs_entry_of_decoded decoded
  exact Frontend.entry_func_info_of_is_entry_small table (entries fe mem)

/-- **`LocalEntry` on the narrow build**, from the closure tables. -/
theorem localEntry_of_tables {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (tablesOk : LiftF0Sites.ClosureTablesF0)
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (tailBif : F0TailBif real) :
    LocalEntry core lifted folded := by
  intro m index spc tpc arity free args width srcHit tgtHit
  obtain ⟨_, linkFuns, _, sourceAt, tables, -⟩ := tablesOk runtime core real lifted folded setting allowed tailBif
  have ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m :=
    fun m mem => ((Narrow.check_narrow_ok tailBif.narrow).2.2.2 m mem).1
  exact calleeEntry_local BootExportNarrow.labelsUniqueF0 funTDecodedF0 uniqueIds setting tailBif.codeFits ranges
    tables (linkFuns _ _ _ tgtHit) (sourceAt _ _ _ _ _ srcHit) args width

/-- **A closure call the source enters, the target enters too, as a callee entry.** -/
theorem closure_enter (pi : LiftF0Sites.PlacedInputs) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (tailBif : F0TailBif real)
    {values : List FullVal} {fn : FullVal} {entry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution runtime folded.tables.exports folded.tables.funs values (.closure fn)
      (.enter entry passed)) :
    ∃ targetEntry : Point,
      LiftIndirect.Resolution runtime lifted.tables.exports lifted.tables.funs values (.closure fn)
        (.enter targetEntry passed) ∧
      LiftMixed.CalleeEntry core lifted ⟨entry, fun i => passed[i]?, [], none⟩
        ⟨targetEntry, fun i => passed[i]?, [], none⟩ := by
  obtain ⟨signatures, _, classes, _, _, _⟩ := pi.closureTables runtime core real lifted folded setting allowed tailBif
  obtain ⟨targetEntry, _, targetResolves⟩ := LiftB0Resolve.resolution_transfer sourceResolves signatures classes
  exact ⟨targetEntry, targetResolves,
    calleeEntry_of_resolutions pi.exportEntry uniqueIds setting tailBif.codeFits tailBif.exportsNotBuiltin
      (localEntry_of_tables pi.closureTables setting allowed tailBif) sourceResolves targetResolves⟩

end BeamcProofs.Top.LiftHopGeneric

/-! ## The continuing half of the closure calls -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift)

variable {World : Type}

/-- A closure call that continues read its closure and arguments and its dispatch continues. -/
theorem callFun_reads {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace} {fnSrc : FullBeam.Src} {args : List FullBeam.Src} {mode : CallMode}
    (exec : LiftGuard.sourceStep runtime source s = FullBeam.exec runtime source.tables s (.callFun fnSrc args mode))
    (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ fn values, fnSrc.read s.frame.regs = some fn ∧ args.mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      (LiftIndirect.Callee.closure fn).call runtime source.tables.exports source.tables.funs s values mode =
        .next events s' := by
  rw [exec] at moves
  simp only [FullBeam.exec] at moves
  cases hf : fnSrc.read s.frame.regs with
  | none => simp [hf] at moves
  | some fn =>
    cases hv : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => simp [hf, hv] at moves
    | some values =>
      simp only [hf, hv] at moves
      exact ⟨fn, values, rfl, rfl, by simpa [LiftIndirect.Callee.call] using moves⟩

/-- **A closure dispatch that continues, on a state without handlers**, enters code or calls a BIF
of an exported closure that returns: a fault and a raising BIF take no step. -/
theorem closure_next_cases {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s s' : State World} {events : Trace} {values : List FullVal} {fn : FullVal} {mode : CallMode}
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : (LiftIndirect.Callee.closure fn).call runtime exports funs s values mode = .next events s') :
    (∃ entry passed, LiftIndirect.Resolution runtime exports funs values (.closure fn) (.enter entry passed)) ∨
    (∃ m f captures value world bifTrace, fn = .fn (.exported m f values.length) captures ∧
      exports m f values.length = .builtin ∧ runtime.isApply m f values.length = false ∧
      runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace)) ∨
    (∃ cost evs entry passed, LiftIndirect.Resolution runtime exports funs values (.closure fn)
      (.unwrapped cost evs (.enter entry passed))) ∨
    (∃ cost evs m f xs value world bifTrace, LiftIndirect.Resolution runtime exports funs values (.closure fn)
      (.unwrapped cost evs (.builtin m f xs)) ∧
      runtime.bifCall s.process s.currentModule m f xs = (.returned value, world, bifTrace)) := by
  rcases LiftClosureFaultStop.closure_call_cases runtime exports funs s values fn mode with
    ⟨entry, passed, enters⟩ | ⟨exc, fault⟩ | ⟨m, f, target, exported, notApply⟩ |
      ⟨cost, evs, inner, unwrapped⟩
  · exact .inl ⟨entry, passed, enters⟩
  · exfalso
    rw [fault.execute] at step
    obtain ⟨_, step⟩ := prepend_next step
    obtain ⟨_, step⟩ := prepend_next step
    exact raise_exits (s := (s.charge runtime 1).2) clear stackClear step
  · cases target with
    | closure m f captures =>
      rw [(LiftIndirect.ExportTarget.closure (values := values) m f captures).execute] at step
      obtain ⟨_, step⟩ := prepend_next step
      obtain ⟨_, step⟩ := prepend_next step
      cases invoked : runtime.bifCall s.process s.currentModule m f values with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        cases outcome with
        | returned value =>
          exact .inr (.inl ⟨m, f, captures, value, world, bifTrace, rfl, exported, notApply, invoked⟩)
        | raised exc =>
          exfalso
          have callResult : runtime.callBif (s.charge runtime 1).2.process (s.charge runtime 1).2.currentModule
              m f values = (.raised exc, { (s.charge runtime 1).2.process with world }, bifTrace) :=
            Runtime.callBif_of_bifStep invoked
          simp only [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported, callResult] at step
          obtain ⟨_, step⟩ := prepend_next step
          exact raise_exits (s := { (s.charge runtime 1).2 with process := { (s.charge runtime 1).2.process with world } })
            clear stackClear step
  · rw [unwrapped.execute] at step
    obtain ⟨_, step⟩ := prepend_next step
    obtain ⟨_, step⟩ := prepend_next step
    cases inner with
    | enter entry passed => exact .inr (.inr (.inl ⟨cost, evs, entry, passed, unwrapped⟩))
    | fault exc =>
      exfalso
      simp only [LiftIndirect.Outcome.exec] at step
      obtain ⟨_, step⟩ := prepend_next step
      obtain ⟨_, step⟩ := prepend_next step
      exact raise_exits (s := ((s.charge runtime 1).2.charge runtime cost).2) clear stackClear step
    | builtin m f xs =>
      cases invoked : runtime.bifCall s.process s.currentModule m f xs with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        cases outcome with
        | returned value =>
          exact .inr (.inr (.inr ⟨cost, evs, m, f, xs, value, world, bifTrace, unwrapped, invoked⟩))
        | raised exc =>
          exfalso
          have callResult : runtime.callBif ((s.charge runtime 1).2.charge runtime cost).2.process
              ((s.charge runtime 1).2.charge runtime cost).2.currentModule m f xs =
              (.raised exc, { ((s.charge runtime 1).2.charge runtime cost).2.process with world }, bifTrace) :=
            Runtime.callBif_of_bifStep invoked
          simp only [LiftIndirect.Outcome.exec, callResult] at step
          obtain ⟨_, step⟩ := prepend_next step
          obtain ⟨_, step⟩ := prepend_next step
          obtain ⟨_, step⟩ := prepend_next step
          exact raise_exits (s := { ((s.charge runtime 1).2.charge runtime cost).2 with
            process := { ((s.charge runtime 1).2.charge runtime cost).2.process with world } }) clear stackClear step
    | unwrapped _ _ _ => cases unwrapped with
      | closureUnwrap _ u => cases u

/-- **Where a placed closure call goes, when the source continues** (`ClosureCallee`): the source's
dispatch enters code (then so does the target's, as a callee entry: `closure_enter`) or calls a
returning BIF of an exported closure (classified alike on both sides: `ClosureTablesF0`). -/
theorem closure_callee (pi : PlacedInputs) {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (tailBif : F0TailBif real)
    {s t s' : State World} {events : Trace} {values : List FullVal} {fn : FullVal} {mode : CallMode}
    (sameModule : s.currentModule = t.currentModule)
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : (LiftIndirect.Callee.closure fn).call runtime folded.tables.exports folded.tables.funs s values mode =
      .next events s') :
    LiftB0FunCalls.ClosureCallee runtime core folded lifted s t values fn := by
  obtain ⟨signatures, _, classes, _, _, reverse⟩ := pi.closureTables runtime core real lifted folded setting allowed tailBif
  rcases closure_next_cases clear stackClear step with ⟨entry, passed, enters⟩ |
    ⟨m, f, captures, value, world, bifTrace, isFn, builtin, notApply, invoked⟩ |
    ⟨cost, evs, entry, passed, enters⟩ | ⟨cost, evs, m, f, xs, value, world, bifTrace, unwrapped, invoked⟩
  · obtain ⟨targetEntry, targetResolves, calleeEntry⟩ := closure_enter pi setting allowed tailBif enters
    exact .enters enters targetResolves calleeEntry
  · have targetBuiltin : lifted.tables.exports m f values.length = .builtin := by
      have same := classes m f values.length
      simp only [LiftB0Resolve.classify, builtin] at same
      cases e : lifted.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
    exact .builtin isFn builtin targetBuiltin sameModule invoked notApply
  · obtain ⟨targetEntry, _, targetResolves⟩ :=
      LiftB0Resolve.resolution_transfer_unwrapped_enter enters signatures classes
    exact .unwrapEnters enters targetResolves
      (calleeEntry_of_unwrapped pi.exportEntry uniqueIds setting tailBif.codeFits tailBif.exportsNotBuiltin
        (localEntry_of_tables pi.closureTables setting allowed tailBif) enters targetResolves)
  · exact .unwrapBuiltin unwrapped
      (LiftB0Resolve.resolution_transfer_unwrapped_other (by intro _ _ h; cases h) unwrapped classes reverse)
      sameModule invoked

/-- The folded source instruction of a placed closure call (`callFun … (.keep 0)`): the tail closure
exactly when the lifter took the call as a tail call. -/
theorem closure_fold {runtime : Runtime World} {core : ssa.SsaProgram} [inst : LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : FramePlacement core s t)
    (plain : s.handlers = []) (uncaught : s.caught = none)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    {tail : Usize} (tailRun : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail)
    (fnSrc : FullBeam.Src) (args : List FullBeam.Src) :
    LiftIndirect.foldInstruction real.canonical real.tailSites s.point
        (.reference (.callFun fnSrc args (.keep 0))) =
      if 0 < tail.val then .tailClosure fnSrc args else .reference (.callFun fnSrc args (.keep 0)) := by
  have op16 : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16 := by
    rcases op with op | op
    · exact .inl (UScalar.eq_of_val_eq (by simpa using op))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using op))
  have exact := real.tailExact inst (by simpa [RealLift.source] using setting.prog) s t site tail plain uncaught ⟨ins, found, op16⟩ tailRun
  by_cases pos : 0 < tail.val
  · have returns := tail_site_returns setting site plain uncaught found op tailRun
      (by simpa [UScalar.lt_equiv] using pos)
    have forwards : LiftIndirect.forwardingReturn real.canonical
        { s.point with pc := s.point.pc + 1 } = true := returns
    simp [LiftIndirect.foldInstruction, exact.mpr pos, forwards, pos]
  · have notSel : real.tailSites s.point = false := by
      cases h : real.tailSites s.point
      · rfl
      · exact absurd (exact.mp h) pos
    simp [LiftIndirect.foldInstruction, notSel, pos]

/-- A placed `call_fun` (75) has a tail decision (`tail_after` runs at the placement's state). -/
theorem closure_tail_run {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop) {ins : beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 75#u16) :
    ∃ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inl opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, _, _, rfl⟩ | ⟨bad, _⟩
  · obtain ⟨tail, tailRun, _⟩ := tailCase
    exact ⟨tail, tailRun⟩
  · exact absurd bad (by decide)

/-- A placed `call_fun2` (178) on a plain or typed X register has a tail decision. -/
theorem closure2_tail_run {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop) {ins : beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 178#u16)
    {tag fnArg : beam.BeamArg} {n : U64} {r : U32} (args : ins.args.val = [tag, .Unsigned n, fnArg])
    (fnX : fnArg = .XReg r ∨ ∃ ty, fnArg = .TypedReg r false ty) :
    ∃ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inr opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok fnArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain ⟨rfl, _⟩ := LiftB0Test.read_x_or_typed fnX readRun
  obtain ⟨tail, tailRun, _⟩ := tailCase
  exact ⟨tail, tailRun⟩

/-- **`call_fun` (75), continuing half.** The source takes the folded instruction at the placement:
the kept closure call (`closure_call_site`) or, when the lifter took it as a tail call, the tail
closure (`closure_tail_site`); where the closure goes is `closure_callee`. -/
theorem placedCont_callFun : PlacedCont LiftAdmit.specCallFun := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched events s' moves
  simp only [LiftAdmit.specCallFun] at op shape
  obtain ⟨n, argsEq, byte⟩ := shape
  obtain ⟨is, ref, pieces⟩ := f0_lowered_reference (List.mem_map.mpr ⟨_, LiftAdmit.mem_callFun, op.symm⟩)
    (by simp [LiftAdmit.dataOpcodes, op]) lowered
  have isEq := lowered_call_fun_exact op argsEq byte ref
  subst isEq
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  -- TODO(L1 shared lemmas, `call_fun_facts`): `xBank`, `valuesFit`.
  have sUncaught : s.frame.caught = none := f0_uncaught setting allowed noHandlers uncaught empty reached
  have opcode16 : ins.opcode = 75#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  have sameModule : s.currentModule = t.currentModule :=
    site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
  have unique := pi.inputs.uniqueIds core real
  have fitsRows := pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site
  have xBankFun := LiftHopGeneric.placed_call_fun_bank site stopAt within found opcode16 argsEq byte
  obtain ⟨xBank, fitsOf⟩ :=
    LiftClosureFaultStop.call_fun_facts site fitsRows stopAt within found opcode16 argsEq byte xBankFun
  obtain ⟨tail, tailRun⟩ := closure_tail_run site stopAt within found opcode16
  have imageEq : instruction = LiftIndirect.foldInstruction real.canonical real.tailSites s.frame.point
      (.reference (.callFun (.reg n.val) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))) := by
    have i := image
    simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at i
    exact i
  rw [closure_fold setting site clear sUncaught found (.inl op) tailRun] at imageEq
  by_cases pos : 0 < tail.val
  · -- the tail closure
    rw [if_pos pos] at imageEq
    subst imageEq
    have exec := LiftGuard.source_fetch_tail_closure runtime folded s fetched clear
    obtain ⟨fn, values, fnRead, valuesRead, dispatch⟩ := callFun_reads exec moves
    have callee := closure_callee pi setting allowed tailBif sameModule clear stackClear dispatch
    exact LiftB0FunCalls.closure_tail_site site setting.links unique fitsRows stopAt within found opcode16 argsEq
      byte xBank fetched
      (fun tail' run' => by
        obtain rfl := Result.ok_injective (tailRun.symm.trans run')
        simpa [UScalar.lt_equiv] using pos)
      clear (by simpa [FullBeam.Src.read] using fnRead) valuesRead callee
  · -- the kept closure call
    rw [if_neg pos] at imageEq
    subst imageEq
    have exec := LiftGuard.source_fetch_reference runtime folded s fetched
    obtain ⟨fn, values, fnRead, valuesRead, dispatch⟩ := callFun_reads exec moves
    have callee := closure_callee pi setting allowed tailBif sameModule clear stackClear dispatch
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have nonTail : ∀ tail', FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail' →
        ¬ 0#usize < tail' := fun tail' run' => by
      obtain rfl := Result.ok_injective (tailRun.symm.trans run')
      simpa [UScalar.lt_equiv] using pos
    exact LiftB0FunCalls.closure_call_site site setting.links unique fitsRows (fitsOf nonTail) stopAt within found
      opcode16 argsEq byte xBank fetched offset nonTail
      clear sUncaught (by simpa [FullBeam.Src.read] using fnRead) valuesRead callee

/-- A constant closure operand of `call_fun2` (an atom, `[]` or a small integer: `F0Src`) is not a
closure. -/
theorem src_const_not_fn {ctx : Frontend.Context} {f : beam.BeamArg} (f0 : LiftAdmit.F0FunSrc f)
    (notReg : ∀ r, f ≠ .XReg r) (notTyped : ∀ r ty, f ≠ .TypedReg r false ty)
    {src : FullBeam.Src} (decoded : ctx.src f = some src)
    {regs : RegFile} {v : FullVal} (read : src.read regs = some v) : ∀ target captures, v ≠ .fn target captures := by
  intro target captures isFn
  subst isFn
  cases f <;> (try simp only [LiftAdmit.F0FunSrc] at f0)
  all_goals first
    | exact notReg _ rfl
    | (subst f0; exact notTyped _ _ rfl)
    | (simp only [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
       simp at decoded
       first
         | (obtain ⟨_, _, rfl⟩ := decoded; simp [FullBeam.Src.read] at read)
         | (subst decoded; simp [FullBeam.Src.read] at read)
         | (rw [← decoded] at read; simp [FullBeam.Src.read] at read))

/-- A closure dispatch on a value that is not a closure does not continue. -/
theorem not_fn_no_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s s' : State World} {events : Trace} {values : List FullVal} {fn : FullVal} {mode : CallMode}
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (notFn : ∀ target captures, fn ≠ .fn target captures)
    (step : (LiftIndirect.Callee.closure fn).call runtime exports funs s values mode = .next events s') : False := by
  rcases closure_next_cases clear stackClear step with ⟨entry, passed, enters⟩ |
    ⟨m, f, captures, value, world, bifTrace, isFn, _, _, _⟩ | ⟨_, _, _, _, enters⟩ |
    ⟨_, _, _, _, _, _, _, _, enters, _⟩
  · cases enters <;> exact notFn _ _ rfl
  · exact notFn _ _ isFn
  · cases enters <;> exact notFn _ _ rfl
  · cases enters <;> exact notFn _ _ rfl

/-- **`call_fun2` (178), continuing half.** As `call_fun`: the closure operand is an X register
(a constant operand is not a closure, so the source does not continue). -/
theorem placedCont_callFun2 : PlacedCont LiftAdmit.specCallFun2 := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched events s' moves
  simp only [LiftAdmit.specCallFun2] at op shape
  obtain ⟨tag, f, n, argsEq, byte, f0⟩ := shape
  obtain ⟨is, ref, pieces⟩ := f0_lowered_reference (List.mem_map.mpr ⟨_, LiftAdmit.mem_callFun2, op.symm⟩)
    (by simp [LiftAdmit.dataOpcodes, op]) lowered
  obtain ⟨fnSrc, decoded, isEq⟩ := lowered_call_fun2_exact op argsEq byte ref
  subst isEq
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  have sUncaught : s.frame.caught = none := f0_uncaught setting allowed noHandlers uncaught empty reached
  have opcode16 : ins.opcode = 178#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  have sameModule : s.currentModule = t.currentModule :=
    site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
  have unique := pi.inputs.uniqueIds core real
  have fitsRows := pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site
  have imageEq : instruction = LiftIndirect.foldInstruction real.canonical real.tailSites s.frame.point
      (.reference (.callFun fnSrc ((List.range n.val).map FullBeam.Src.reg) (.keep 0))) := by
    have i := image
    simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at i
    exact i
  -- the source's dispatch continues
  have dispatchNext : ∃ fn values, fnSrc.read s.frame.regs = some fn ∧
      ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      ∃ mode, (LiftIndirect.Callee.closure fn).call runtime folded.tables.exports folded.tables.funs s values mode =
        .next events s' := by
    by_cases sel : (real.tailSites s.frame.point && LiftIndirect.forwardingReturn real.canonical
        { s.frame.point with pc := s.frame.point.pc + 1 }) = true
    · simp only [LiftIndirect.foldInstruction, sel, if_true] at imageEq
      subst imageEq
      obtain ⟨fn, values, r, v, d⟩ :=
        callFun_reads (LiftGuard.source_fetch_tail_closure runtime folded s fetched clear) moves
      exact ⟨fn, values, r, v, _, d⟩
    · simp only [LiftIndirect.foldInstruction, sel, if_false, Bool.false_eq_true] at imageEq
      subst imageEq
      obtain ⟨fn, values, r, v, d⟩ := callFun_reads (LiftGuard.source_fetch_reference runtime folded s fetched) moves
      exact ⟨fn, values, r, v, _, d⟩
  have xBranch : ∀ r (fnX : f = .XReg r ∨ ∃ ty, f = .TypedReg r false ty),
      ∃ width, ContinuingSite runtime folded lifted core s t width := by
    intro r fnX
    have srcEq : fnSrc = .reg r.val := by
      rcases fnX with rfl | ⟨ty, rfl⟩
      · simp only [Frontend.Context.src, Frontend.source, Frontend.register] at decoded
        split at decoded
        · simp only [Option.map_some] at decoded
          exact (Option.some.inj (show some (FullBeam.Src.reg r.val) = some fnSrc from decoded)).symm
        · simp [Frontend.immediate] at decoded
      · simp only [Frontend.Context.src, Frontend.source, Frontend.register] at decoded
        split at decoded
        · simp only [Option.map_some] at decoded
          exact (Option.some.inj (show some (FullBeam.Src.reg r.val) = some fnSrc from decoded)).symm
        · simp [Frontend.immediate] at decoded
    subst srcEq
    obtain ⟨tail, tailRun⟩ := closure2_tail_run site stopAt within found opcode16 argsEq fnX
    rw [closure_fold setting site clear sUncaught found (.inr op) tailRun] at imageEq
    have rBelow : r.val < site.state.lay.nx.val := by
      have fMem : f ∈ ins.args.val := by simp [argsEq]
      rcases fnX with rfl | ⟨ty, rfl⟩
      · simpa [RegisterBelow] using pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt
          within found (.XReg r) fMem
      · simpa [RegisterBelow] using pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt
          within found (.TypedReg r false ty) fMem
    obtain ⟨xBank, rBank, fitsOf⟩ :=
      LiftClosureFaultStop.call_fun2_facts site fitsRows stopAt within found opcode16 argsEq fnX rBelow
        (fun ids run => pi.inputs.xArgs runtime core real lifted folded s.frame t.frame site n ids ins stop _ setting
        found stopAt within (ImplicitX.implicit_x_call_fun2 (n := n) opcode16 (by simp [argsEq]))
        (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega)
        (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega) run byte)
    by_cases pos : 0 < tail.val
    · rw [if_pos pos] at imageEq
      subst imageEq
      obtain ⟨fn, values, fnRead, valuesRead, dispatch⟩ :=
        callFun_reads (LiftGuard.source_fetch_tail_closure runtime folded s fetched clear) moves
      have callee := closure_callee pi setting allowed tailBif sameModule clear stackClear dispatch
      exact LiftB0FunCalls.closure2_tail_site site setting.links unique fitsRows stopAt within found opcode16
        argsEq fnX byte xBank rBank fetched
        (fun tail' run' => by
          obtain rfl := Result.ok_injective (tailRun.symm.trans run')
          simpa [UScalar.lt_equiv] using pos)
        clear (by simpa [FullBeam.Src.read] using fnRead) valuesRead callee
    · rw [if_neg pos] at imageEq
      subst imageEq
      obtain ⟨fn, values, fnRead, valuesRead, dispatch⟩ :=
        callFun_reads (LiftGuard.source_fetch_reference runtime folded s fetched) moves
      have callee := closure_callee pi setting allowed tailBif sameModule clear stackClear dispatch
      have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
      have nonTail : ∀ tail', FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail' →
          ¬ 0#usize < tail' := fun tail' run' => by
        obtain rfl := Result.ok_injective (tailRun.symm.trans run')
        simpa [UScalar.lt_equiv] using pos
      exact LiftB0FunCalls.closure2_call_site site setting.links unique fitsRows (fitsOf nonTail) stopAt within
        found opcode16 argsEq fnX byte xBank rBank fetched offset nonTail
        clear sUncaught (by simpa [FullBeam.Src.read] using fnRead) valuesRead callee
  cases f with
  | XReg r => exact xBranch r (.inl rfl)
  | TypedReg r isY ty =>
    have hfalse : isY = false := by simpa [LiftAdmit.F0FunSrc] using f0
    subst hfalse
    exact xBranch r (.inr ⟨ty, rfl⟩)
  | _ =>
    exfalso
    obtain ⟨fn, values, fnRead, _, mode, dispatch⟩ := dispatchNext
    exact not_fn_no_next clear stackClear
      (src_const_not_fn f0 (fun r h => by cases h) (fun r ty h => by cases h) decoded fnRead) dispatch

end BeamcProofs.Top.LiftF0Sites
