import BeamcProofs.Top.LiftHopF0FrameLayout
import BeamcProofs.Top.LiftHopF0Inside
import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftClosureFaultStop
import BeamcProofs.Top.TailSiteReturns
import BeamcProofs.Top.LiftHopF0PlacedOrLabel

/-! **The stop halves of the closure calls' `placed` field** (`call_fun` 75, `call_fun2` 178).

A placed closure call that does not continue faults (`badfun`, `badarity`, an undefined exported
closure) or calls a BIF through an exported closure that raises or, in tail position, returns to an
empty stack. The source instruction is the folded image of `callFun … (.keep 0)`: a `tailClosure`
exactly where the lifter tail-calls (`TailSitesExact`, with `tail_site_returns` for the forwarding
`return`), else the kept call. The target's row is `LiftClosureFaultStop.closure_target` /
`closure2_target`, and the stop site is `keep_closure_stop` / `tail_closure_stop`. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift)

open private lowerSingle arguments from BeamcProofs.Frontend.DecodeInstructions

/-- `call_fun` (75) lowers to the kept closure call of `x[n]` on `x[0..n)`. -/
theorem lowered_call_fun75 {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} {n : U64} (op : ins.opcode.val = 75) (args : ins.args.val = [.Unsigned n])
    (byte : n.val ≤ 255) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    is = [.callFun (.reg n.val) ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize hargs : ins.args.val = a at ref
  rw [args] at hargs
  subst hargs
  simp only [lowerSingle, arguments, byte, if_true] at ref
  simpa using ref.symm

/-- `call_fun2` (178) lowers to the kept closure call of its decoded closure source on `x[0..n)`. -/
theorem lowered_call_fun178 {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} {tag f : beam.BeamArg} {n : U64} (op : ins.opcode.val = 178)
    (args : ins.args.val = [tag, .Unsigned n, f]) (byte : n.val ≤ 255)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ src, ctx.src f = some src ∧ is = [.callFun src ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize hargs : ins.args.val = a at ref
  rw [args] at hargs
  subst hargs
  simp only [lowerSingle] at ref
  cases hf : ctx.src f with
  | none => simp [hf] at ref
  | some src =>
    simp only [hf, arguments, byte, if_true] at ref
    exact ⟨src, rfl, by simpa using ref.symm⟩

/-- The source image of a kept closure call: the fold of the call itself. -/
theorem image_callFun {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {fn : FullBeam.Src} {args : List FullBeam.Src} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.callFun fn args (.keep 0))) instruction) :
    instruction = LiftIndirect.foldInstruction real.canonical real.tailSites point
      (.reference (.callFun fn args (.keep 0))) := by
  rw [image]
  rfl

/-- A closure call that is not stuck reads its closure and its arguments. -/
theorem closure_call_reads {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {fn : FullBeam.Src} {args : List FullBeam.Src} {instruction : LiftGuard.SourceInstruction}
    (fetched : source.fetch s.frame.point = some instruction)
    (shape : instruction = .reference (.callFun fn args (.keep 0)) ∨ instruction = .tailClosure fn args)
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ f values, fn.read s.frame.regs = some f ∧ args.mapM (FullBeam.Src.read s.frame.regs) = some values := by
  have step : ∃ mode, LiftGuard.sourceStep runtime source s =
      FullBeam.exec runtime source.tables s (.callFun fn args mode) := by
    rcases shape with rfl | rfl
    · exact ⟨_, LiftGuard.source_fetch_reference runtime source s fetched⟩
    · exact ⟨_, LiftGuard.source_fetch_tailClosure runtime source s fetched⟩
  obtain ⟨mode, step⟩ := step
  rw [step] at notStuck
  cases h1 : fn.read s.frame.regs with
  | none => simp [FullBeam.exec, h1] at notStuck
  | some f =>
    cases h2 : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => simp [FullBeam.exec, h1, h2] at notStuck
    | some values => exact ⟨f, values, rfl, rfl⟩

/-- The fold of a kept closure call is the call or its `tailClosure`. -/
theorem fold_callFun_cases (source : LiftGuard.SourceProgram) (selected : Point → Bool) (point : Point)
    (fn : FullBeam.Src) (args : List FullBeam.Src) :
    LiftIndirect.foldInstruction source selected point (.reference (.callFun fn args (.keep 0))) =
        .reference (.callFun fn args (.keep 0)) ∨
      LiftIndirect.foldInstruction source selected point (.reference (.callFun fn args (.keep 0))) =
        .tailClosure fn args := by
  simp only [LiftIndirect.foldInstruction]
  split <;> simp

/-- **The stop half at a placed closure call, from the target's call row.** The fold of the
source's kept call follows the lifter's tail decision; the call is a stop site on either side. -/
theorem closure_call_stop {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (classes : ∀ m f a, LiftB0Resolve.classify lifted.tables.exports m f a =
      LiftB0Resolve.classify folded.tables.exports m f a)
    (reverse : ∀ m index e', lifted.tables.funs m index = some e' →
      ∃ e, folded.tables.funs m index = some e ∧ e.signature = e'.signature)
    {s t : State World} (agree : StatesAgree core lifted s t) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    (clear : s.frame.handlers = []) (caught : s.frame.caught = none)
    {fnSrc : FullBeam.Src} {args : List FullBeam.Src} {instruction : LiftGuard.SourceInstruction}
    (image : instruction = LiftIndirect.foldInstruction real.canonical real.tailSites s.frame.point
      (.reference (.callFun fnSrc args (.keep 0))))
    (fetched : folded.fetch s.frame.point = some instruction)
    {fn : FullVal} {values : List FullVal}
    (fnRead : fnSrc.read s.frame.regs = some fn)
    (valuesRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (target : LiftClosureFaultStop.ClosureTarget core site lifted fn values)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
  have sameModule : s.currentModule = t.currentModule :=
    site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  have opcode16 : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16 := by
    rcases op with op | op
    · exact .inl (UScalar.eq_of_val_eq (by simpa using op))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using op))
  have exact := fun tail (run : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail) =>
    real.tailExact _ setting.prog s.frame t.frame site tail clear caught ⟨ins, found, opcode16⟩ run
  obtain ⟨funOp, operands, funRead, targetRead, tailRow | keepRow⟩ := target
  · -- the lifter tail-calls: the source is the folded `tailClosure`
    obtain ⟨tail, tailRun, pos, fetchedT⟩ := tailRow
    have selected : real.tailSites s.frame.point = true := (exact tail tailRun).mpr (by scalar_tac)
    have returns := tail_site_returns setting site clear caught found op tailRun pos
    have forwards : LiftIndirect.forwardingReturn real.canonical
        { s.frame.point with pc := s.frame.point.pc + 1 } = true := returns
    have isTail : instruction = .tailClosure fnSrc args := by
      rw [image]
      simp [LiftIndirect.foldInstruction, selected, forwards]
    rw [isTail] at fetched
    exact LiftClosureFaultStop.tail_closure_stop fetched fnRead funRead valuesRead targetRead fetchedT classes reverse
      clear targetClear agree sameModule noNext notStuck
  · -- a kept call row: the source keeps the call
    obtain ⟨⟨tail, tailRun, notPos⟩, dst, fetchedT⟩ := keepRow
    have selected : real.tailSites s.frame.point = false := by
      cases h : real.tailSites s.frame.point
      · rfl
      · exact absurd (show 0#usize < tail by have := (exact tail tailRun).mp h; scalar_tac) notPos
    have isKeep : instruction = .reference (.callFun fnSrc args (.keep 0)) := by
      rw [image]
      simp [LiftIndirect.foldInstruction, selected]
    rw [isKeep] at fetched
    exact LiftClosureFaultStop.keep_closure_stop fetched fnRead funRead valuesRead targetRead fetchedT classes reverse
      clear targetClear agree sameModule noNext notStuck

/-- Where the lifter tail-calls, the source's kept closure call is folded to `tailClosure`. -/
theorem fold_tail {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : FramePlacement core s t) (clear : s.handlers = []) (caught : s.caught = none)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    {tail : Usize} (tailRun : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail)
    (pos : 0#usize < tail) (fnSrc : FullBeam.Src) (args : List FullBeam.Src) :
    LiftIndirect.foldInstruction real.canonical real.tailSites s.point
      (.reference (.callFun fnSrc args (.keep 0))) = .tailClosure fnSrc args := by
  have opcode16 : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16 := by
    rcases op with op | op
    · exact .inl (UScalar.eq_of_val_eq (by simpa using op))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using op))
  have selected : real.tailSites s.point = true :=
    (real.tailExact _ setting.prog s t site tail clear caught ⟨ins, found, opcode16⟩ tailRun).mpr (by scalar_tac)
  have returns := tail_site_returns setting site clear caught found op tailRun pos
  have forwards : LiftIndirect.forwardingReturn real.canonical
        { s.point with pc := s.point.pc + 1 } = true := returns
  simp [LiftIndirect.foldInstruction, selected, forwards]

/-- Where the lifter keeps the call, the source's kept closure call stays. -/
theorem fold_keep {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : FramePlacement core s t) (clear : s.handlers = []) (caught : s.caught = none)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    {tail : Usize} (tailRun : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail)
    (notPos : ¬ 0#usize < tail) (fnSrc : FullBeam.Src) (args : List FullBeam.Src) :
    LiftIndirect.foldInstruction real.canonical real.tailSites s.point
      (.reference (.callFun fnSrc args (.keep 0))) = .reference (.callFun fnSrc args (.keep 0)) := by
  have opcode16 : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16 := by
    rcases op with op | op
    · exact .inl (UScalar.eq_of_val_eq (by simpa using op))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using op))
  have selected : real.tailSites s.point = false := by
    cases h : real.tailSites s.point
    · rfl
    · exact absurd (show 0#usize < tail by
        have := (real.tailExact _ setting.prog s t site tail clear caught ⟨ins, found, opcode16⟩ tailRun).mp h
        scalar_tac) notPos
  simp [LiftIndirect.foldInstruction, selected]

/-- A decoded atom, `[]` or small integer is not a function. -/
theorem const_read_not_fn {ctx : Frontend.Context} {c : beam.BeamArg} {src : FullBeam.Src}
    {regs : RegFile} {fn : FullVal}
    (constant : (∃ a, c = .Atom a) ∨ c = .Nil ∨ ∃ v, c = .LiteralInt v)
    (decoded : ctx.src c = some src) (read : src.read regs = some fn) :
    ∀ target env, fn ≠ .fn target env := by
  intro target env same
  subst same
  cases src with
  | reg r =>
    rcases constant with ⟨a, rfl⟩ | rfl | ⟨v, rfl⟩ <;>
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
  | lit x =>
    simp only [FullBeam.Src.read, Option.some.injEq] at read
    subst read
    rcases constant with ⟨a, rfl⟩ | rfl | ⟨v, rfl⟩ <;>
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded

set_option maxHeartbeats 1600000 in
/-- **`call_fun2` of a constant, the stop half.** The constant is not a function: the source faults
with `badfun`, and so does the target's call row behind the silent read of the constant. -/
theorem closure2_const_stop {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (classes : ∀ m f a, LiftB0Resolve.classify lifted.tables.exports m f a =
      LiftB0Resolve.classify folded.tables.exports m f a)
    (reverse : ∀ m index e', lifted.tables.funs m index = some e' →
      ∃ e, folded.tables.funs m index = some e ∧ e.signature = e'.signature)
    {s t : State World} (agree : StatesAgree core lifted s t) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 178) {tag c : beam.BeamArg} {n : U64}
    (args : ins.args.val = [tag, .Unsigned n, c]) (byte : n.val ≤ 255)
    (constant : (∃ a, c = .Atom a) ∨ c = .Nil ∨ ∃ v, c = .LiteralInt v)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (clear : s.frame.handlers = []) (caught : s.frame.caught = none)
    {src : FullBeam.Src} (decoded : site.context.src c = some src)
    {instruction : LiftGuard.SourceInstruction}
    (image : instruction = LiftIndirect.foldInstruction real.canonical real.tailSites s.frame.point
      (.reference (.callFun src ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (fetched : folded.fetch s.frame.point = some instruction)
    {fn : FullVal} {values : List FullVal}
    (fnRead : src.read s.frame.regs = some fn)
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    (notFn : ∀ target env, fn ≠ .fn target env)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
  have opcode16 : ins.opcode = 178#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := placementInsideF0 runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  have behind := LiftClosureFaultStop.closure2_const_target (runtime := runtime) site setting.links
    (uniqueIds core real) site.lifted.rows
    stopAt within found opcode16 args byte constant linked
    (fun ids xRun => xArgsBelow_frames runtime core real lifted folded s.frame t.frame site n ids ins stop _ setting
        found stopAt within (ImplicitX.implicit_x_call_fun2 (n := n) opcode16 (by simp [args]))
        (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega)
        (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega) xRun byte)
    clear caught decoded fnRead valuesRead
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  obtain ⟨exc, fault⟩ := LiftClosureFaultStop.not_fn_faults (runtime := runtime) folded.tables.exports folded.tables.funs values notFn
  obtain ⟨u, setup, funOp, operands, pre, funRead, targetRead, tailRow | keepRow⟩ := behind
  · obtain ⟨tail, tailRun, pos, fetchedT⟩ := tailRow
    rw [image, fold_tail setting site clear caught found (.inr op) tailRun pos] at fetched
    exact LiftClosureFaultStop.fault_stop_behind pre
      (.foldedClosure fetched clear rfl fnRead funRead valuesRead targetRead) fetchedT fault classes reverse
      clear targetClear noNext agree
  · obtain ⟨⟨tail, tailRun, notPos⟩, dst, fetchedT⟩ := keepRow
    rw [image, fold_keep setting site clear caught found (.inr op) tailRun notPos] at fetched
    exact LiftClosureFaultStop.fault_stop_behind pre
      (.closure fetched fnRead funRead valuesRead targetRead) fetchedT fault classes reverse
      clear targetClear noNext agree

set_option maxHeartbeats 1600000 in
/-- **`call_fun` (75), the stop half.** -/
theorem placedStop_callFun : PlacedStop LiftAdmit.specCallFun := by
  placed_start LiftAdmit.mem_callFun
  intro noNext
  obtain ⟨n, args, byte⟩ := shape
  have opcode16 : ins.opcode = 75#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain rfl := lowered_call_fun75 op args byte ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have img := image_callFun image
  obtain ⟨_, _, classes, _, _, reverse⟩ :=
    pi.closureTables runtime core real lifted folded setting allowed tailBif
  have caught := f0_uncaught setting allowed noHandlers uncaught empty reached
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨fn, values, fnRead, valuesRead⟩ := closure_call_reads (runtime := runtime) fetched
    (by rw [img]; exact fold_callFun_cases _ _ _ _ _) notStuck
  have target := LiftClosureFaultStop.closure_target site setting.links (pi.inputs.uniqueIds core real)
    (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) stopAt within found opcode16
    args byte (LiftHopGeneric.placed_call_fun_bank site stopAt within found opcode16 args byte)
    clear caught
    (by simpa [FullBeam.Src.read] using fnRead) valuesRead
  exact closure_call_stop setting classes reverse agree site found (.inl op) clear caught
    img fetched fnRead valuesRead target noNext notStuck

set_option maxHeartbeats 1600000 in
/-- **`call_fun2` (178), the stop half.** An X-register closure is `closure2_target`; a constant
closure (an atom, `[]`, a small integer) is not a function, so both sides fault with `badfun`. -/
theorem placedStop_callFun2 : PlacedStop LiftAdmit.specCallFun2 := by
  placed_start LiftAdmit.mem_callFun2
  intro noNext
  obtain ⟨tag, f, n, args, byte, f0Src⟩ := shape
  have opcode16 : ins.opcode = 178#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨src, srcOk, rfl⟩ := lowered_call_fun178 op args byte ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have img := image_callFun image
  obtain ⟨_, _, classes, _, _, reverse⟩ :=
    pi.closureTables runtime core real lifted folded setting allowed tailBif
  have caught := f0_uncaught setting allowed noHandlers uncaught empty reached
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨fn, values, fnRead, valuesRead⟩ := closure_call_reads (runtime := runtime) fetched
    (by rw [img]; exact fold_callFun_cases _ _ _ _ _) notStuck
  have immediates := pi.immediates runtime core real lifted folded s t setting tailBif site
  have linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted :=
    ⟨immediates.1, immediates.2, site.lifted.pushed⟩
  have xBranch : ∀ r (fnX : f = .XReg r ∨ ∃ ty, f = .TypedReg r false ty),
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
    intro r fnX
    have srcEq : src = .reg r.val := by
      rcases fnX with rfl | ⟨ty, rfl⟩
      · simp only [Frontend.Context.src, Frontend.source, Frontend.register] at srcOk
        split at srcOk
        · simpa using srcOk.symm
        · simp [Frontend.immediate] at srcOk
      · simp only [Frontend.Context.src, Frontend.source, Frontend.register] at srcOk
        split at srcOk
        · simpa using srcOk.symm
        · simp [Frontend.immediate] at srcOk
    subst srcEq
    have rBelow : r.val < site.state.lay.nx.val := by
      have fMem : f ∈ ins.args.val := by simp [args]
      rcases fnX with rfl | ⟨ty, rfl⟩
      · simpa [RegisterBelow] using pi.inputs.below runtime core real lifted folded s t ins setting site
          stop stopAt within found (.XReg r) fMem
      · simpa [RegisterBelow] using pi.inputs.below runtime core real lifted folded s t ins setting site
          stop stopAt within found (.TypedReg r false ty) fMem
    have target := LiftClosureFaultStop.closure2_target site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) stopAt within found opcode16
      args fnX byte rBelow
      (fun ids xRun => pi.inputs.xArgs runtime core real lifted folded s.frame t.frame site n ids ins stop _ setting
        found stopAt within (ImplicitX.implicit_x_call_fun2 (n := n) opcode16 (by simp [args]))
        (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega)
        (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega) xRun byte)
      clear caught (by simpa [FullBeam.Src.read] using fnRead) valuesRead
    exact closure_call_stop setting classes reverse agree site found (.inr op) clear caught
      img fetched fnRead valuesRead target noNext notStuck
  cases f with
  | XReg r => exact xBranch r (.inl rfl)
  | TypedReg r isY ty =>
    have hfalse : isY = false := by simpa [LiftAdmit.F0FunSrc] using f0Src
    subst hfalse
    exact xBranch r (.inr ⟨ty, rfl⟩)
  | Atom a =>
    exact closure2_const_stop setting classes reverse agree site found op args byte (.inl ⟨a, rfl⟩) linked
      clear caught srcOk img fetched fnRead valuesRead (const_read_not_fn (.inl ⟨a, rfl⟩) srcOk fnRead) noNext
  | Nil =>
    exact closure2_const_stop setting classes reverse agree site found op args byte (.inr (.inl rfl)) linked
      clear caught srcOk img fetched fnRead valuesRead (const_read_not_fn (.inr (.inl rfl)) srcOk fnRead) noNext
  | LiteralInt v =>
    exact closure2_const_stop setting classes reverse agree site found op args byte (.inr (.inr ⟨v, rfl⟩)) linked
      clear caught srcOk img fetched fnRead valuesRead (const_read_not_fn (.inr (.inr ⟨v, rfl⟩)) srcOk fnRead)
      noNext
  | _ => exact absurd f0Src (by simp [LiftAdmit.F0FunSrc])

end BeamcProofs.Top.LiftF0Sites
