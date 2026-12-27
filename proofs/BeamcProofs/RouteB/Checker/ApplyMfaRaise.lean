import BeamcProofs.CertCheck.TailVals
import BeamcProofs.RouteB.Checker.BifRaise

/-!
# A dynamic apply that raises (TAIL-APPLY-RUN; the `0` answer of `applyMfa .terms`)

`CallRt ApplyMfa` answers `0` for a module or a function that is no atom (`badarg`), for a name that is neither a
builtin nor an export (`undef`), and for a builtin that raises. The source at its `TailCallApply` (`BifVals.ApplyRow`)
or at its `CallApply` (`BifVals.CallApplyRow`), unwinds the same exception:

* `applyRow_step`, `callApplyRow_step`: the source's step is the call of the values it reads (`ApplyStep`);
* `apply_badarg`, `apply_undef`, `apply_raised` (and `applyRow_*` at `TailCallApply`): the source's step unwinds it from
  the process after the call (`RaiseFrom.RaisesFrom`), one for each; with no handler in any frame that ends the run
  (`BifRaise.ends_noHandlers`);
* `rowRaises_terms`: the row's side (`CutUnwindEntry.RowRaises`), the twin of `CutUnwindEntry.rowRaises_packed`.

The consumer is `RtcallClause.ResolverSite.raised` at an `ApplyMfa` call.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ApplyMfaRaise

open BeamcProofs.CertCheck.BifReturn (step_callApply step_tailApply)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow)
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (charge_erase)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (RowRaises)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom low_of_unwind)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr xWord)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.SsaSym.Ext (ProcKeep)
open BeamcProofs.Top

variable {World : Type}

/-! ## The source's step -/

section Source
variable {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
  {m fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vm vf : FullVal} {vs : List FullVal}

/-- **The source's step is a dynamic apply** of `vm`, `vf` and `vs`, which answers as `mode` says. -/
def ApplyStep (X : CutCtx World) (σ : State World) (vm vf : FullVal) (vs : List FullVal) (mode : CallMode) : Prop :=
  FullSsa.step X.runtime X.code σ = apply X.runtime X.code.exports X.code.funs σ vm vf vs mode

/-- The source's step at a `CallApply` is the call of its operands' values. -/
theorem callApplyRow_step {k : Nat} {dst : BeamcCore.Opt.ssa.ValId}
    (row : CallApplyRow X σ b k sb dst m fn us vm vf vs) (md : σ.currentModule = X.m) :
    ApplyStep X σ vm vf vs (.keep (slot X.entry dst)) := by
  unfold ApplyStep
  rw [(step_callApply row.code row.hb md row.pc row.hk row.nc).2]
  simp only [execTerm, row.mod, row.func, row.args]

/-- The source's step at a `TailCallApply` is the call of its operands' values. -/
theorem applyRow_step (row : ApplyRow X σ b sb m fn us vm vf vs) (md : σ.currentModule = X.m) :
    ApplyStep X σ vm vf vs .tail := by
  unfold ApplyStep
  rw [step_tailApply row.code row.hb md row.pc row.term]
  simp only [execTerm, row.mod, row.func, row.args]

/-- The call of two atoms: the charge, the call's event, and the export table's answer. -/
theorem apply_atoms (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World) (a f : Nat)
    (args : List FullVal) (mode : CallMode) :
    apply runtime exports funs s (.atom a) (.atom f) args mode =
      TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend [.evApply a f args]
        (invokeExport runtime exports funs (s.charge runtime 1).2 a f args mode)) := rfl

/-- **A module or a function that is no atom**: `badarg`. -/
theorem apply_badarg {mode : CallMode} (step : ApplyStep X σ vm vf vs mode)
    (clear : σ.frame.handlers = []) (bad : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs badarg { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  refine ⟨(σ.charge X.runtime 1).1, (σ.charge X.runtime 1).2.process, charge_erase σ 1,
    ⟨c1, c2, c3, rfl, id, fun _ => id⟩, low_of_unwind ?_ clear⟩
  rw [show FullSsa.step X.runtime X.code σ = _ from step]
  unfold apply
  rw [show σ.charge X.runtime 1 = ((σ.charge X.runtime 1).1, (σ.charge X.runtime 1).2) from rfl]
  simp only
  split
  · exact absurd ⟨rfl, rfl⟩ (bad _ _)
  · rfl

/-- **A name the source's export table does not have**: `undef`. -/
theorem apply_undef {a f : Nat} {mode : CallMode} (step : ApplyStep X σ (.atom a) (.atom f) vs mode)
    (clear : σ.frame.handlers = []) (notApply : X.runtime.isApply a f vs.length = false)
    (undefined : X.code.exports a f vs.length = .undefined) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs ⟨.error, .atom atomUndef, .nil⟩ { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  refine ⟨(σ.charge X.runtime 1).1 ++ [.evApply a f vs], (σ.charge X.runtime 1).2.process, ?_,
    ⟨c1, c2, c3, rfl, id, fun _ => id⟩, low_of_unwind ?_ clear⟩
  · rw [eraseInternalEvents_append, charge_erase σ 1]
    rfl
  · rw [show FullSsa.step X.runtime X.code σ = _ from step, apply_atoms,
      invokeExport_of_not_apply _ _ _ _ _ notApply]
    simp only [invokeResolved, undefined]
    exact tprepend_prepend _ _ _

/-- **A builtin that raises `e`**: owing the builtin's events. -/
theorem apply_raised {a f : Nat} {mode : CallMode} (step : ApplyStep X σ (.atom a) (.atom f) vs mode)
    (clear : σ.frame.handlers = []) (notApply : X.runtime.isApply a f vs.length = false)
    (builtin : X.code.exports a f vs.length = .builtin) (plain : ∀ address, FullVal.matchCtx address ∉ vs)
    {e : Exception} (raised : (X.runtime.bifStep σ.process.world σ.currentModule a f vs).1 = .raised e) :
    ∃ trs pr, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f vs).2.2 ∧
      Called X.runtime σ { σ with process := pr } a f vs ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f vs with ⟨o, w, tb⟩
  rw [hb] at raised
  simp only at raised
  subst raised
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f vs =
      (.raised e, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  refine ⟨(σ.charge X.runtime 1).1 ++ ([.evApply a f vs] ++ tb), { (σ.charge X.runtime 1).2.process with world := w },
    ?_, ⟨by rw [hb], c2, c3⟩, low_of_unwind ?_ clear⟩
  · rw [eraseInternalEvents_append, eraseInternalEvents_append, charge_erase σ 1]
    rfl
  · rw [show FullSsa.step X.runtime X.code σ = _ from step, apply_atoms,
      invokeExport_of_not_apply _ _ _ _ _ notApply]
    simp only [invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    show TracedStep.prepend (σ.charge X.runtime 1).1 (TracedStep.prepend [.evApply a f vs] (TracedStep.prepend tb
      (unwind { (σ.charge X.runtime 1).2.process with world := w } e σ.frame σ.stack))) = _
    rw [tprepend_prepend, tprepend_prepend, List.append_assoc]


theorem applyRow_badarg (row : ApplyRow X σ b sb m fn us vm vf vs) (md : σ.currentModule = X.m)
    (clear : σ.frame.handlers = []) (bad : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs badarg { σ with process := pr } :=
  apply_badarg (applyRow_step row md) clear bad

theorem applyRow_undef {a f : Nat} (row : ApplyRow X σ b sb m fn us (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (clear : σ.frame.handlers = [])
    (notApply : X.runtime.isApply a f vs.length = false) (undefined : X.code.exports a f vs.length = .undefined) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs ⟨.error, .atom atomUndef, .nil⟩ { σ with process := pr } :=
  apply_undef (applyRow_step row md) clear notApply undefined

theorem applyRow_raised {a f : Nat} (row : ApplyRow X σ b sb m fn us (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (clear : σ.frame.handlers = [])
    (notApply : X.runtime.isApply a f vs.length = false) (builtin : X.code.exports a f vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {e : Exception}
    (raised : (X.runtime.bifStep σ.process.world σ.currentModule a f vs).1 = .raised e) :
    ∃ trs pr, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f vs).2.2 ∧
      Called X.runtime σ { σ with process := pr } a f vs ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } :=
  apply_raised (applyRow_step row md) clear notApply builtin plain raised

end Source

/-! ## The row's side -/

/-- **The resolver of terms that raises** (`CutUnwindEntry.rowRaises_packed` for `applyMfa .terms`). `vm`, `vf`: the
values of C arguments 1 and 2. `bad`, `atoms`: the source ends its run with `badarg` where one is no atom, with the
builtin's exception where they name an admitted builtin, and with `undef` where they name no export of the image. -/
theorem rowRaises_terms {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {σs : State World}
    {σt : MachEv.State World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (hsem : row.sem = .applyMfa .terms exportOf) {vm vf : FullVal}
    (rm : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vm)
    (rf : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vf) {n : Nat}
    (arity : (P.arch.arg σt.m 3).toNat = n) (small : n < mabi.xMax)
    (bad : (∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) → ∃ trs, eraseInternalEvents trs = [] ∧
      stepEnds (low P.runtime P.code) σs (trs ++ [.evExit badarg]) (.exited badarg))
    (builtin : ∀ a f, vm = .atom a → vf = .atom f → F0Builtin (P.prog.atomName a) (P.prog.atomName f) n →
      ∀ (vals : List FullVal) (outcome : BifOutcome) (w₁ : World) (tr : Trace),
        ArgsRepr (heapView P.arch P.prog σt) ((List.range n).map fun i => xWord mabi σt i) vals →
        P.runtime.bifStep σt.proc.world (P.prog.modAtom σt.func) a f vals = (outcome, w₁, tr) →
        ∃ e trs, outcome = .raised e ∧ eraseInternalEvents trs = eraseInternalEvents tr ∧
          stepEnds (low P.runtime P.code) σs (trs ++ [.evExit e]) (.exited e))
    (missing : ∀ a f, vm = .atom a → vf = .atom f → ¬ F0Builtin (P.prog.atomName a) (P.prog.atomName f) n →
      exportOf a f n = none ∧ ∃ trs, eraseInternalEvents trs = [] ∧
        stepEnds (low P.runtime P.code) σs (trs ++ [.evExit ⟨.error, .atom atomUndef, .nil⟩])
          (.exited ⟨.error, .atom atomUndef, .nil⟩)) : RowRaises P mabi row σs σt := by
  refine ⟨by rw [hsem]; nofun, fun tr σt' hrs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hsem] at hS
  simp only [MachEv.RowSem.holds, arity] at hS
  obtain ⟨vm', vf', rm', rf', hS⟩ := hS
  obtain rfl : vm = vm' := FullRepr.functional rm rm'
  obtain rfl : vf = vf' := FullRepr.functional rf rf'
  by_cases atoms : ∃ a f, vm = .atom a ∧ vf = .atom f
  · obtain ⟨a, f, rfl, rfl⟩ := atoms
    simp only [small, ↓reduceIte, MachEv.resolveMfa] at hS
    obtain ⟨byName, -, -, hS⟩ := hS
    by_cases hb : F0Builtin (P.prog.atomName a) (P.prog.atomName f) n
    · rw [if_pos (Or.inl hb)] at hS
      obtain ⟨vals, outcome, hargs, -, hstep, hout⟩ := hS
      obtain ⟨e, trs, rfl, htr, hsrc⟩ := builtin a f rfl rfl hb vals outcome w₁ tr hargs hstep
      exact ⟨hout.1, e, trs, htr, hsrc, hout.2⟩
    · obtain ⟨none, trs, htr, hsrc⟩ := missing a f rfl rfl hb
      rw [if_neg fun h => hb (h.elim id byName), none] at hS
      obtain ⟨rfl, -, hret, hexc, -⟩ := hS
      exact ⟨hret, _, trs, htr, hsrc, hexc⟩
  · have no : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f) := fun a f h => atoms ⟨a, f, h⟩
    obtain ⟨trs, htr, hsrc⟩ := bad no
    split at hS
    · exact absurd ⟨rfl, rfl⟩ (no _ _)
    · obtain ⟨rfl, -, hret, hexc⟩ := hS
      exact ⟨hret, badarg, trs, htr, hsrc, hexc⟩

end BeamcProofs.RouteB.Checker.ApplyMfaRaise
