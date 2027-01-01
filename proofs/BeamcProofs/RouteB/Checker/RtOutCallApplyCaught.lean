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
open BeamcProofs.CertCheck.BifReturn (BifBack)
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (blockPc exceptionTarget exec_caughtCall instrExt_caughtCall operand slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.ApplyMfaReturn (SrcRet applyCont)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow (applyStep_unwrapped run)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (CallApplyCaughtRow)
open BeamcProofs.Sim.MachEv (ArgsRepr LaneRepr heapView)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {X : CutCtx World} {σ : State World} {b k : Nat}
  {sb : BeamcCore.Opt.ssa.SsaBlock} {dst m fn : BeamcCore.Opt.ssa.ValId}
  {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {eg : BeamcCore.Opt.ssa.BlockId}
  {vm vf : FullVal} {vs : List FullVal}

/-- At a `CallApplyCaughtRow` with `exceptionTarget = some xt` in a clean frame (`σ.frame.handlers = []`),
`FullSsa.step` runs `finishCaughtCall` around the lowered `.callApply` term. -/
theorem callApplyCaughtRow_step {xt : FullSsa.ExceptionTarget}
    (row : CallApplyCaughtRow X σ b k sb dst m fn us eg vm vf vs)
    (md : σ.currentModule = X.m)
    (het : exceptionTarget X.f X.base eg = some xt)
    (clean : σ.frame.handlers = []) :
    FullSsa.step X.runtime X.code σ =
      finishCaughtCall σ xt.handler
        (callApply X.runtime X.code.exports X.code.funs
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
  have hap : callApply X.runtime X.code.exports X.code.funs σh (.atom m₀) (.atom f₀) vs
      (.keep (slot X.entry dst)) =
      (run X.runtime X.code.exports X.code.funs (σh.charge X.runtime 1).2 (.keep (slot X.entry dst))
        (unwrapApply X.runtime m₀ f₀ vs)).prepend [.evTick] := by
    rfl
  rw [hstep]
  refine ⟨[.evTick], rfl, ?_⟩
  simp only [hap, enters, finishCaughtCall, entered, σh, applyCont, State.charge, State.advance, State.atPc,
    enterCall, TracedStep.prepend, List.append_nil]
  simp [clean]

end BeamcProofs.RouteB.Checker.RtOutCallApplyCaught
