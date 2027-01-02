import BeamcProofs.RouteB.Checker.ApplyMfaRaise
import BeamcProofs.RouteB.Checker.ApplyMfaReturn
import BeamcProofs.RouteB.Checker.RtOutApplyMfa

/-!
# Source step lemmas for caught dynamic applies (`CallApply ... (some eg)`)

Mirrors `CallApplyRow`'s lemmas (`ApplyMfaRaise.callApplyRow_step`, `ApplyMfaReturn.callApplyRow_lands`,
`callApplyRow_both`, `callApplyRow_entered`) for `RtOutApplyMfa.CallApplyCaughtRow`, where `CoreToFullSsa` lowers the
row to `.ext (.caughtCall (.callApply ...) xt)`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutCallApplyCaught

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (exceptionTarget exec_caughtCall operand slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.ApplyMfaReturn (applyCont)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow (apply_atoms run)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (CallApplyCaughtRow)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {X : CutCtx World} {σ : State World} {b k : Nat}
  {sb : BeamcCore.Opt.ssa.SsaBlock} {dst m fn : BeamcCore.Opt.ssa.ValId}
  {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {eg : BeamcCore.Opt.ssa.BlockId}
  {vm vf : FullVal} {vs : List FullVal}

/-- At a `CallApplyCaughtRow` with `exceptionTarget = some xt` in a clean frame (`σ.frame.handlers = []`),
`FullSsa.step` runs `finishCaughtCall` around `FullSsa.apply`. -/
theorem callApplyCaughtRow_step {xt : FullSsa.ExceptionTarget}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg vm vf vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = []) :
    FullSsa.step X.runtime X.code σ =
      finishCaughtCall σ xt.handler
        (FullMachine.apply X.runtime X.code.exports X.code.funs
          { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
          vm vf vs (.keep (slot X.entry dst))) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := row.code
  obtain rfl : sb = blk := Option.some.inj (row.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ row.hk
  have hrow : rw' = .ext (.caughtCall
      (.callApply (operand X.entry m) (operand X.entry fn)
        (us.val.map (operand X.entry)) (.keep (slot X.entry dst))) xt) := by
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
    rw [show BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.CallApply dst m fn us (some eg)) =
      some (.CallApply dst m fn us none, eg) from rfl] at lowered
    dsimp only at lowered
    rw [het] at lowered
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
  subst hrow
  rw [BeamcProofs.SsaSym.Ext.step_at (by rw [md, row.pc]; exact hcode k _ hrw)]
  rw [exec_caughtCall X.runtime X.code σ _ xt rfl clean]
  simp only [execTerm, row.mod, row.func, row.args]

/-- Stepping a caught `CallApply` that enters a compiled function `⟨a, pc⟩` pushes
`{ applyCont σ (slot X.entry dst) with callHandler := some xt.handler }` onto `σ.stack`. -/
theorem callApplyCaughtRow_entered {m₀ f₀ a pc : Nat} {ys : List FullVal} {xt : FullSsa.ExceptionTarget}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = [])
    (enters : ∀ (s : State World) (mode : CallMode),
      run X.runtime X.code.exports X.code.funs s mode (unwrapApply X.runtime m₀ f₀ vs) =
        enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ =
        .next evs (entered X.runtime
          { σ with stack := { applyCont σ (slot X.entry dst) with callHandler := some xt.handler } :: σ.stack }
          a pc ys) := by
  have hstep := callApplyCaughtRow_step row md het clean
  let σh : State World := { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
  rw [hstep, apply_atoms, BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, enters]
  have hch := BeamcProofs.CertCheck.TailVals.charge_erase (runtime := X.runtime) σh 1
  have hev : eraseInternalEvents (unwrapApply X.runtime m₀ f₀ vs).events = [] :=
    BeamcProofs.RouteB.Checker.ApplyUnwrapRow.erase_unwrap (unwrapApply_events X.runtime m₀ f₀ vs)
  refine ⟨(σh.charge X.runtime 1).1 ++ ([Event.evApply m₀ f₀ vs] ++ (unwrapApply X.runtime m₀ f₀ vs).events), ?_, ?_⟩
  · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, hch, hev]
    rfl
  · simp only [finishCaughtCall, entered, σh, applyCont, State.charge, State.advance, State.atPc,
      enterCall, TracedStep.prepend]
    simp [clean]

/-- **A builtin that returns `v` to a caught `CallApply`** (`ApplyMfaReturn.callApplyRow_lands`):
the source lands at the next row with `v` in `dst`, restoring `σ.stack` and keeping `handlers = []`. -/
theorem callApplyCaughtRow_lands {m₀ f₀ a f : Nat} {xt : FullSsa.ExceptionTarget}
    {xs : List FullVal} {evs₀ : Trace} {c₀ : Nat} {v : FullVal}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = [])
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs₀ c₀)
    (builtin : X.code.exports a f xs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ xs)
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = [] ∧ σ'.frame.caught = σ.frame.caught := by
  let σh : State World := { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
  obtain ⟨c1, -, -, -⟩ := BeamcProofs.CertCheck.SrcBif.charge_keeps σh X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hch := BeamcProofs.CertCheck.TailVals.charge_erase (runtime := X.runtime) σh 1
  have hev : eraseInternalEvents (unwrapApply X.runtime m₀ f₀ vs).events = [] :=
    BeamcProofs.RouteB.Checker.ApplyUnwrapRow.erase_unwrap (unwrapApply_events X.runtime m₀ f₀ vs)
  have hstep_eq : FullSsa.step X.runtime X.code σ =
      .next ((σh.charge X.runtime 1).1 ++ ([Event.evApply m₀ f₀ vs] ++ ((unwrapApply X.runtime m₀ f₀ vs).events ++ (tb ++ []))))
        { ({ σh with process := { (σh.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
            (σh.frame.regs.write (slot X.entry dst) v) with
          frame := { (({ σh with process := { (σh.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
            (σh.frame.regs.write (slot X.entry dst) v)).frame with handlers := [] },
          stack := σ.stack } := by
    rw [callApplyCaughtRow_step row md het clean, apply_atoms,
      BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, unwraps]
    simp only [run, invokeResolved, builtin, Runtime.callBif,
      Runtime.bifCall_of_no_ctx plain, State.charge, Spec.charge, State.currentModule,
      σh, finishCaughtCall, TracedStep.prepend]
    simp only [State.currentModule] at hb
    rw [hb]
    simp only [List.map_nil, List.nil_append]
    rfl
  refine ⟨_, _, hstep_eq, ?_, ?_, rfl, rfl, rfl⟩
  · simp [State.withRegs, RegFile.write, σh]
  · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, hch, hev]
    simp only [BeamcProofs.Opt.FullPassSound.eraseInternalEvents, List.filter_cons, List.filter_nil,
      List.nil_append, List.append_nil]
    rfl

/-- **A builtin that raises `e` inside a caught `CallApply`** catches at `xt.handler`, restoring `σ.stack` and
leaving `frame.handlers = []`. -/
theorem callApplyCaughtRow_raised {m₀ f₀ a f : Nat} {xt : FullSsa.ExceptionTarget}
    {xs : List FullVal} {evs₀ : Trace} {c₀ : Nat} {e : Exception}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = [])
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs₀ c₀)
    (builtin : X.code.exports a f xs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ xs)
    (raised : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .raised e) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      σ'.frame.point.pc = xt.handler.target ∧
      σ'.frame.caught = some (xt.handler, e) ∧
      σ'.frame.handlers = [] ∧
      σ'.stack = σ.stack ∧
      σ'.currentModule = σ.currentModule ∧
      σ'.frame.regs = σ.frame.regs ∧
      σ'.process = { (σ.charge X.runtime 1).2.process with
        world := (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.1 } ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 := by
  let σh : State World := { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
  obtain ⟨c1, -, -, -⟩ := BeamcProofs.CertCheck.SrcBif.charge_keeps σh X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at raised
  simp only at raised
  subst raised
  have hch := BeamcProofs.CertCheck.TailVals.charge_erase (runtime := X.runtime) σh 1
  have hev : eraseInternalEvents (unwrapApply X.runtime m₀ f₀ vs).events = [] :=
    BeamcProofs.RouteB.Checker.ApplyUnwrapRow.erase_unwrap (unwrapApply_events X.runtime m₀ f₀ vs)
  have hstep_eq : FullSsa.step X.runtime X.code σ =
      .next ((σh.charge X.runtime 1).1 ++ ([Event.evApply m₀ f₀ vs] ++ ((unwrapApply X.runtime m₀ f₀ vs).events ++ (tb ++ []))))
        { frame := { σ.frame with point := { σ.frame.point with pc := xt.handler.target },
                                  handlers := [], caught := some (xt.handler, e) },
          stack := σ.stack,
          process := { (σh.charge X.runtime 1).2.process with world := w } } := by
    rw [callApplyCaughtRow_step row md het clean, apply_atoms,
      BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, unwraps]
    simp only [run, invokeResolved, builtin, Runtime.callBif,
      Runtime.bifCall_of_no_ctx plain, State.charge, Spec.charge, State.currentModule,
      σh, State.raise, unwind, finishCaughtCall, TracedStep.prepend]
    simp only [State.currentModule] at hb
    rw [hb]
    simp only [List.map_nil, List.nil_append]
  refine ⟨_, _, hstep_eq, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [State.charge, Spec.charge, σh, hb]
  · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, hch, hev]
    simp only [BeamcProofs.Opt.FullPassSound.eraseInternalEvents, List.filter_cons, List.filter_nil,
      List.nil_append, List.append_nil]
    rfl

/-- **A caught `CallApply` whose module or function is no atom** catches `badarg` at `xt.handler`. -/
theorem callApplyCaughtRow_badarg {xt : FullSsa.ExceptionTarget}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg vm vf vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = [])
    (bad : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      σ'.frame.point.pc = xt.handler.target ∧
      σ'.frame.caught = some (xt.handler, ⟨.error, .atom atomBadarg, .nil⟩) ∧
      σ'.frame.handlers = [] ∧
      σ'.stack = σ.stack ∧
      σ'.currentModule = σ.currentModule ∧
      σ'.frame.regs = σ.frame.regs ∧
      σ'.process = (σ.charge X.runtime 1).2.process ∧
      eraseInternalEvents tr = [] := by
  let σh : State World := { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
  have hch := BeamcProofs.CertCheck.TailVals.charge_erase (runtime := X.runtime) σh 1
  have hstep_eq : FullSsa.step X.runtime X.code σ =
      .next (σh.charge X.runtime 1).1
        { frame := { σ.frame with point := { σ.frame.point with pc := xt.handler.target },
                                  handlers := [], caught := some (xt.handler, ⟨.error, .atom atomBadarg, .nil⟩) },
          stack := σ.stack,
          process := (σh.charge X.runtime 1).2.process } := by
    rw [callApplyCaughtRow_step row md het clean]
    unfold FullMachine.apply
    cases vm <;> cases vf
    all_goals first
      | exact absurd ⟨rfl, rfl⟩ (bad _ _)
      | (simp only [State.raise, State.charge, Spec.charge, unwind, finishCaughtCall, TracedStep.prepend,
          σh, List.map_nil, List.nil_append, List.append_nil]; rfl)
  exact ⟨_, _, hstep_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hch⟩

/-- **A caught `CallApply` whose unwrapped call raises `e` regardless of state** (`undef`, `badarity`, unwrap error)
catches `e` at `xt.handler`, emitting no observable events. -/
theorem callApplyCaughtRow_ends_from {m₀ f₀ : Nat} {xt : FullSsa.ExceptionTarget} {e : Exception}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = [])
    (raises : ∀ s : State World,
      run X.runtime X.code.exports X.code.funs s (.keep (slot X.entry dst)) (unwrapApply X.runtime m₀ f₀ vs) = s.raise e) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      σ'.frame.point.pc = xt.handler.target ∧
      σ'.frame.caught = some (xt.handler, e) ∧
      σ'.frame.handlers = [] ∧
      σ'.stack = σ.stack ∧
      σ'.currentModule = σ.currentModule ∧
      σ'.frame.regs = σ.frame.regs ∧
      σ'.process = (σ.charge X.runtime 1).2.process ∧
      eraseInternalEvents tr = [] := by
  let σh : State World := { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
  have hch := BeamcProofs.CertCheck.TailVals.charge_erase (runtime := X.runtime) σh 1
  have hev : eraseInternalEvents (unwrapApply X.runtime m₀ f₀ vs).events = [] :=
    BeamcProofs.RouteB.Checker.ApplyUnwrapRow.erase_unwrap (unwrapApply_events X.runtime m₀ f₀ vs)
  have hstep_eq : FullSsa.step X.runtime X.code σ =
      .next ((σh.charge X.runtime 1).1 ++ ([Event.evApply m₀ f₀ vs] ++ (unwrapApply X.runtime m₀ f₀ vs).events))
        { frame := { σ.frame with point := { σ.frame.point with pc := xt.handler.target },
                                  handlers := [], caught := some (xt.handler, e) },
          stack := σ.stack,
          process := (σh.charge X.runtime 1).2.process } := by
    rw [callApplyCaughtRow_step row md het clean, apply_atoms,
      BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, raises]
    simp only [State.raise, State.charge, Spec.charge, unwind, finishCaughtCall, TracedStep.prepend,
      σh, List.map_nil, List.nil_append, List.append_nil]
  refine ⟨_, _, hstep_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
    BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, hch, hev]
  rfl

end BeamcProofs.RouteB.Checker.RtOutCallApplyCaught
