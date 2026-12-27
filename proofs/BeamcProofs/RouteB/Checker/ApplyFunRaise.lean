import BeamcProofs.RouteB.Checker.ApplyFunRow
import BeamcProofs.RouteB.Checker.ApplyMfaRaise

/-!
# A closure call that raises (`APPLY-VIA-CALLFUN-MACH`; the `0` answer of `RowSem.applyFun`)

`CallRt ApplyFun` answers `0` for what `funUnwrap` produces: a non-fun (`badfun`), an export fun or local fun of
another arity (`badarity`), a builtin that raises, an unexported name (`undef`), or an unwrapping of `erlang:apply/2,3`
that fails. The source at its `TailCallFun` (`BifVals.FunRow`) or at its `CallFun` (`BifVals.CallFunRow`), with no
handler in any frame, ends its run with the same exception:

* `funRow_step`, `callFunRow_step`: the source's step is the call of the values it reads (`ApplyFunRow.FunStep`);
* `fun_raised`, `fun_ends`: the source's step, where a builtin raises, and in every other case;
* `rowRaises_fun`: the row's side (`CutUnwindEntry.RowRaises`), the twin of `ApplyMfaRaise.rowRaises_terms`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ApplyFunRaise

open BeamcProofs.CertCheck.BifReturn (step_callFun step_tailFun)
open BeamcProofs.CertCheck.BifVals (CallFunRow FunRow)
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.SrcBif (charge_keeps)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.ApplyFunRow
open BeamcProofs.RouteB.Checker.ApplyMfaRaise (raise_charged)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers RowRaises unwind_noHandler)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom low_of_unwind)
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.SsaSym.Ext (ProcKeep)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr xWord)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Top

variable {World : Type}

/-! ## The source's step -/

section Source
variable {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
  {fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vf : FullVal} {vs : List FullVal}

/-- The source's step at a `CallFun` is the call of its operands' values. -/
theorem callFunRow_step {k : Nat} {dst : BeamcCore.Opt.ssa.ValId}
    (row : CallFunRow X σ b k sb dst fn us vf vs) (md : σ.currentModule = X.m) :
    FunStep X σ vf vs (.keep (slot X.entry dst)) := by
  unfold FunStep
  rw [(step_callFun row.code row.hb md row.pc row.hk row.nc).2]
  simp only [execTerm, row.func, row.args]

/-- The source's step at a `TailCallFun` is the call of its operands' values. -/
theorem funRow_step (row : FunRow X σ b sb fn us vf vs) (md : σ.currentModule = X.m) :
    FunStep X σ vf vs .tail := by
  unfold FunStep
  rw [step_tailFun row.code row.hb md row.pc row.term]
  simp only [execTerm, row.func, row.args]

/-- **A closure call that raises whatever its state**: the source unwinds `e` from the process after the charge. -/
theorem fun_ends_from {mode : CallMode} (step : FunStep X σ vf vs mode) (clear : σ.frame.handlers = [])
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps) {e : Exception} (raises : ∀ s : State World,
      run X.runtime X.code.exports X.code.funs s mode (funUnwrap X.runtime.isApply vf vs) = s.raise e) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped step notLegacy
  refine ⟨trs, (σ.charge X.runtime 1).2.process, her, ⟨c1, c2, c3, rfl, id, fun _ => id⟩, low_of_unwind ?_ clear⟩
  rw [h0, raises]
  rfl

/-- **A builtin that raises `e`**: the source unwinds `e`, owing the builtin's events. `a`, `f`, `xs`: what the closure
call unwraps to. -/
theorem fun_raised_from {a f c : Nat} {xs : List FullVal} {evs : Trace} {mode : CallMode}
    (step : FunStep X σ vf vs mode) (clear : σ.frame.handlers = []) (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs c)
    (builtin : X.code.exports a f xs.length = .builtin) (plain : ∀ address, FullVal.matchCtx address ∉ xs)
    {e : Exception} (raised : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .raised e) :
    ∃ trs pr, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } ∧
      pr = { (σ.charge X.runtime 1).2.process with world := (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.1 } := by
  obtain ⟨c1, -, -, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at raised
  simp only at raised
  subst raised
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
      (.raised e, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped step notLegacy
  refine ⟨trs ++ tb, { (σ.charge X.runtime 1).2.process with world := w }, ?_, low_of_unwind ?_ clear, rfl⟩
  · simp [eraseInternalEvents_append, her]
  · rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    show TracedStep.prepend trs (TracedStep.prepend tb
      (unwind { (σ.charge X.runtime 1).2.process with world := w } e σ.frame σ.stack)) = _
    exact tprepend_prepend _ _ _

/-- **A closure call that raises whatever its state**: the run's end, no event shown. -/
theorem fun_ends {mode : CallMode} (step : FunStep X σ vf vs mode) (hn : NoHandlers σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps) {e : Exception} (raises : ∀ s : State World,
      run X.runtime X.code.exports X.code.funs s mode (funUnwrap X.runtime.isApply vf vs) = s.raise e) :
    ∃ trs, eraseInternalEvents trs = [] ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped step notLegacy
  refine ⟨trs, her, ?_⟩
  rw [h0, raises, raise_charged hn]
  rfl

/-- **A builtin that raises `e`**: the run's end, owing the builtin's events. `a`, `f`, `xs`: what the closure call
unwraps to. -/
theorem fun_raised {a f c : Nat} {xs : List FullVal} {evs : Trace} {mode : CallMode}
    (step : FunStep X σ vf vs mode) (hn : NoHandlers σ) (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs c)
    (builtin : X.code.exports a f xs.length = .builtin) (plain : ∀ address, FullVal.matchCtx address ∉ xs)
    {e : Exception} (raised : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .raised e) :
    ∃ trs, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  obtain ⟨c1, -, -, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at raised
  simp only at raised
  subst raised
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
      (.raised e, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped step notLegacy
  refine ⟨trs ++ tb, ?_, ?_⟩
  · simp [eraseInternalEvents_append, her]
  · rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    show TracedStep.prepend trs (TracedStep.prepend tb
      (unwind { (σ.charge X.runtime 1).2.process with world := w } e σ.frame σ.stack)) = _
    rw [unwind_noHandler _ _ hn.1 hn.2]
    simp only [TracedStep.prepend, List.append_assoc]

end Source

/-! ## The row's side -/

/-- **The closure call that raises** (`ApplyMfaRaise.rowRaises_terms` for `RowSem.applyFun`). -/
theorem rowRaises_fun {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {σs : State World}
    {σt : MachEv.State World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (hsem : row.sem = .applyFun exportOf) {vf : FullVal}
    (rf : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vf) {vs : List FullVal}
    (arity : (P.arch.arg σt.m 2).toNat = vs.length)
    (repr : ArgsRepr (heapView P.arch P.prog σt) ((List.range vs.length).map fun i => xWord mabi σt i) vs)
    (builtin : ∀ a f xs evs c,
      funUnwrap P.prog.isApply vf vs = .call a f xs evs c →
      F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length →
      ∀ (outcome : BifOutcome) (w₁ : World) (tr : Trace),
        P.runtime.bifStep σt.proc.world (P.prog.modAtom σt.func) a f xs = (outcome, w₁, tr) →
        ∃ e trs, outcome = .raised e ∧ eraseInternalEvents trs = eraseInternalEvents tr ∧
          stepEnds (low P.runtime P.code) σs (trs ++ [.evExit e]) (.exited e))
    (missing : ∀ a f xs evs c,
      funUnwrap P.prog.isApply vf vs = .call a f xs evs c →
      ¬ F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length →
      exportOf a f xs.length = none ∧ ∃ trs, eraseInternalEvents trs = [] ∧
        stepEnds (low P.runtime P.code) σs (trs ++ [.evExit ⟨.error, .atom atomUndef, .nil⟩])
          (.exited ⟨.error, .atom atomUndef, .nil⟩))
    (arityOff : ∀ fv m index n caps xs evs c,
      funUnwrap P.prog.isApply vf vs = .localFun fv m index n caps xs evs c →
      n ≠ xs.length ∧ ∃ trs, eraseInternalEvents trs = [] ∧
        stepEnds (low P.runtime P.code) σs
          (trs ++ [.evExit ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩])
          (.exited ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩))
    (fails : ∀ e evs c,
      funUnwrap P.prog.isApply vf vs = .raise e evs c →
      ∃ trs, eraseInternalEvents trs = [] ∧
        stepEnds (low P.runtime P.code) σs (trs ++ [.evExit e]) (.exited e)) : RowRaises P mabi row σs σt := by
  refine ⟨by rw [hsem]; nofun, fun tr σt' hrs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hsem] at hS
  have u := resolveUnwrapped_of_applyFun hS rf arity repr
  cases hu : funUnwrap P.prog.isApply vf vs with
  | call a f xs evs c =>
    rw [hu] at u
    obtain ⟨byName, -, u⟩ := u
    by_cases hb : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
    · rw [if_pos (Or.inl hb)] at u
      obtain ⟨outcome, -, hstep, hout⟩ := u
      obtain ⟨e, trs, rfl, htr, hsrc⟩ := builtin _ _ _ _ _ hu hb outcome w₁ tr hstep
      exact ⟨hout.1, e, trs, htr, hsrc, hout.2⟩
    · obtain ⟨none, trs, htr, hsrc⟩ := missing _ _ _ _ _ hu hb
      rw [if_neg fun h => hb (h.elim id byName), none] at u
      obtain ⟨rfl, -, hret, hexc, -⟩ := u
      exact ⟨hret, _, trs, htr, hsrc, hexc⟩
  | localFun fv m index n caps xs evs c =>
    obtain ⟨ne, trs, htr, hsrc⟩ := arityOff _ _ _ _ _ _ _ _ hu
    rw [hu] at u
    have u : MachEv.resolveLocal P.arch mabi P.prog σt tr w₁ σt' fv m index n caps xs := u
    unfold MachEv.resolveLocal at u
    rw [if_neg ne] at u
    obtain ⟨rfl, -, hret, hexc⟩ := u
    exact ⟨hret, _, trs, htr, hsrc, hexc⟩
  | raise e evs c =>
    obtain ⟨trs, htr, hsrc⟩ := fails _ _ _ hu
    rw [hu] at u
    obtain ⟨rfl, -, hret, hexc⟩ := u
    exact ⟨hret, e, trs, htr, hsrc, hexc⟩

end BeamcProofs.RouteB.Checker.ApplyFunRaise
