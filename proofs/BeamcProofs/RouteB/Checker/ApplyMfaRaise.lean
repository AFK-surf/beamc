import BeamcProofs.RouteB.Checker.ApplyUnwrapRow
import BeamcProofs.RouteB.Checker.BifRaise

/-!
# A dynamic apply that raises (TAIL-APPLY-RUN; the `0` answer of `applyMfa .terms`)

`CallRt ApplyMfa` answers `0` for a module or a function that is no atom (`badarg`), and at two atoms for what their
call unwraps to (`unwrapApply`; itself, off `erlang:apply/2,3`): a builtin that raises, a name that is neither a builtin
nor an export (`undef`), a local fun of another arity (`badarity`), or an unwrapping that fails. The source at its
`TailCallApply` (`BifVals.ApplyRow`) or at its `CallApply` (`BifVals.CallApplyRow`), with no handler in any frame, ends
its run with the same exception:

* `applyRow_step`, `callApplyRow_step`: the source's step is the call of the values it reads
  (`ApplyUnwrapRow.ApplyStep`);
* `apply_badarg`, `apply_raised`, `apply_ends`: the source's step, where an operand is no atom, where a builtin raises,
  and in every other case;
* `rowRaises_terms`: the row's side (`CutUnwindEntry.RowRaises`), the twin of `CutUnwindEntry.rowRaises_packed`.

The consumer is `RtcallClause.ResolverSite.raised` at an `ApplyMfa` call.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ApplyMfaRaise

open BeamcProofs.CertCheck.BifReturn (step_callApply step_callBif step_tailApply)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow CallBifApplyRow)
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (charge_erase)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers RowRaises unwind_noHandler)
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

/-- The source's step at a `CallBif` paired with a packed export `B_CALL_APPLY` barrier is the external call of its
operands' values. -/
theorem callBifApplyRow_step {k : Nat} {dst : BeamcCore.Opt.ssa.ValId} {ma fa : U32}
    (row : CallBifApplyRow X σ b k sb dst ma fa us vs) (md : σ.currentModule = X.m) :
    FullSsa.step X.runtime X.code σ =
      callExt X.runtime X.code.exports X.code.funs σ ma.val fa.val vs (.keep (slot X.entry dst)) := by
  rw [step_callBif row.code row.hb md row.pc row.hk]
  simp only [execTerm, row.args]

/-- The source's step at a `CallBif` with an exception edge `some xt` paired with a packed export `B_CALL_APPLY`
trampoline barrier. -/
theorem callBifApplyTrampRow_step {k : Nat} {dst : BeamcCore.Opt.ssa.ValId} {ma fa : U32}
    {xt : BeamcCore.Opt.ssa.BlockId}
    (row : BeamcProofs.CertCheck.BifVals.CallBifApplyTrampRow X σ b k sb dst ma fa us xt vs)
    (md : σ.currentModule = X.m) :
    FullSsa.step X.runtime X.code σ =
      callExt X.runtime X.code.exports X.code.funs σ ma.val fa.val vs (.keep (slot X.entry dst)) := by
  rw [step_callBif row.code row.hb md row.pc row.hk]
  simp only [execTerm, row.args]

/-- With no handler in any frame a raise after the charge ends the run. -/
theorem raise_charged {runtime : Runtime World} (hn : NoHandlers σ) (e : Exception) :
    (σ.charge runtime 1).2.raise e = .done [.evExit e] (.exited e) := by
  unfold State.raise
  exact unwind_noHandler _ _ hn.1 hn.2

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

/-- **A call that raises whatever its state**: the source unwinds `e` from the process after the charge. -/
theorem apply_ends_from {a f : Nat} {mode : CallMode} (step : ApplyStep X σ (.atom a) (.atom f) vs mode)
    (clear : σ.frame.handlers = []) {e : Exception} (raises : ∀ s : State World,
      run X.runtime X.code.exports X.code.funs s mode (unwrapApply X.runtime a f vs) = s.raise e) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped step
  refine ⟨trs, (σ.charge X.runtime 1).2.process, her, ⟨c1, c2, c3, rfl, id, fun _ => id⟩, low_of_unwind ?_ clear⟩
  rw [h0, raises]
  rfl

/-- **A builtin that raises `e`**: the source unwinds `e`, owing the builtin's events. `a`, `f`, `xs`: what the call
unwraps to. -/
theorem apply_raised_from {m₀ f₀ a f c : Nat} {xs : List FullVal} {evs : Trace} {mode : CallMode}
    (step : ApplyStep X σ (.atom m₀) (.atom f₀) vs mode) (clear : σ.frame.handlers = [])
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs c)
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
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped step
  refine ⟨trs ++ tb, { (σ.charge X.runtime 1).2.process with world := w }, ?_, low_of_unwind ?_ clear, rfl⟩
  · simp [eraseInternalEvents_append, her]
  · rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    show TracedStep.prepend trs (TracedStep.prepend tb
      (unwind { (σ.charge X.runtime 1).2.process with world := w } e σ.frame σ.stack)) = _
    exact tprepend_prepend _ _ _

/-- **A call that raises whatever its state**: the run's end, no event shown. -/
theorem apply_ends {a f : Nat} {mode : CallMode} (step : ApplyStep X σ (.atom a) (.atom f) vs mode)
    (hn : NoHandlers σ) {e : Exception} (raises : ∀ s : State World,
      run X.runtime X.code.exports X.code.funs s mode (unwrapApply X.runtime a f vs) = s.raise e) :
    ∃ trs, eraseInternalEvents trs = [] ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped step
  refine ⟨trs, her, ?_⟩
  rw [h0, raises, raise_charged hn]
  rfl

/-- **A builtin that raises `e`**: the run's end, owing the builtin's events. `a`, `f`, `xs`: what the call unwraps
to. -/
theorem apply_raised {m₀ f₀ a f c : Nat} {xs : List FullVal} {evs : Trace} {mode : CallMode}
    (step : ApplyStep X σ (.atom m₀) (.atom f₀) vs mode) (hn : NoHandlers σ)
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs c)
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
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped step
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

/-- **The resolver of terms that raises** (`CutUnwindEntry.rowRaises_packed` for `applyMfa .terms`). `vm`, `vf`: the
values of C arguments 1 and 2; `vs`: the arguments. The source ends its run with `badarg` where one of the two is no atom
(`bad`); else, by what the call unwraps to, with the builtin's exception where it names an admitted builtin (`builtin`),
with `undef` where it names no export of the image (`missing`), with `badarity` at a local fun (`arityOff`), and with the
unwrapping's own exception (`fails`). -/
theorem rowRaises_terms {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {σs : State World}
    {σt : MachEv.State World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (hsem : row.sem = .applyMfa .terms exportOf) {vm vf : FullVal}
    (rm : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vm)
    (rf : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vf) {vs : List FullVal}
    (arity : (P.arch.arg σt.m 3).toNat = vs.length) (small : vs.length < mabi.xMax)
    (repr : ArgsRepr (heapView P.arch P.prog σt) ((List.range vs.length).map fun i => xWord mabi σt i) vs)
    (bad : (∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) → ∃ trs g, eraseInternalEvents trs = [] ∧
      RaiseFrom.RaisesFrom P.runtime P.code σs trs badarg g)
    (builtin : ∀ m₀ f₀, vm = .atom m₀ → vf = .atom f₀ → ∀ a f xs evs c,
      unwrapApplyBy P.prog.isApply m₀ f₀ vs = .call a f xs evs c →
      F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length →
      ∀ (outcome : BifOutcome) (w₁ : World) (tr : Trace),
        P.runtime.bifStep σt.proc.world (P.prog.modAtom σt.func) a f xs = (outcome, w₁, tr) →
        ∃ e trs g, outcome = .raised e ∧ eraseInternalEvents trs = eraseInternalEvents tr ∧
          RaiseFrom.RaisesFrom P.runtime P.code σs trs e g)
    (missing : ∀ m₀ f₀, vm = .atom m₀ → vf = .atom f₀ → ∀ a f xs evs c,
      unwrapApplyBy P.prog.isApply m₀ f₀ vs = .call a f xs evs c →
      ¬ F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length →
      exportOf a f xs.length = none ∧ ∃ trs g, eraseInternalEvents trs = [] ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs ⟨.error, .atom atomUndef, .nil⟩ g)
    (arityOff : ∀ m₀ f₀, vm = .atom m₀ → vf = .atom f₀ → ∀ fv m index n caps xs evs c,
      unwrapApplyBy P.prog.isApply m₀ f₀ vs = .localFun fv m index n caps xs evs c →
      n ≠ xs.length ∧ ∃ trs g, eraseInternalEvents trs = [] ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs
          ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩ g)
    (fails : ∀ m₀ f₀, vm = .atom m₀ → vf = .atom f₀ → ∀ e evs c,
      unwrapApplyBy P.prog.isApply m₀ f₀ vs = .raise e evs c →
      ∃ trs g, eraseInternalEvents trs = [] ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs e g) : RowRaises P mabi row σs σt := by
  refine ⟨by rw [hsem]; nofun, fun tr σt' hrs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hsem] at hS
  by_cases atoms : ∃ a f, vm = .atom a ∧ vf = .atom f
  · obtain ⟨m₀, f₀, rfl, rfl⟩ := atoms
    have u := resolveUnwrapped_of_terms hS rm rf arity small repr
    cases hu : unwrapApplyBy P.prog.isApply m₀ f₀ vs with
    | call a f xs evs c =>
      rw [hu] at u
      obtain ⟨byName, -, u⟩ := u
      by_cases hb : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
      · rw [if_pos (Or.inl hb)] at u
        obtain ⟨outcome, -, hstep, hout⟩ := u
        obtain ⟨e, trs, g, rfl, htr, hsrc⟩ := builtin m₀ f₀ rfl rfl _ _ _ _ _ hu hb outcome w₁ tr hstep
        exact ⟨hout.1, e, trs, g, htr, hsrc, hout.2⟩
      · obtain ⟨none, trs, g, htr, hsrc⟩ := missing m₀ f₀ rfl rfl _ _ _ _ _ hu hb
        rw [if_neg fun h => hb (h.elim id byName), none] at u
        obtain ⟨rfl, -, hret, hexc, -⟩ := u
        exact ⟨hret, _, trs, g, htr, hsrc, hexc⟩
    | localFun fv m index n caps xs evs c =>
      obtain ⟨ne, trs, g, htr, hsrc⟩ := arityOff m₀ f₀ rfl rfl _ _ _ _ _ _ _ _ hu
      rw [hu] at u
      have u : MachEv.resolveLocal P.arch mabi P.prog σt tr w₁ σt' fv m index n caps xs := u
      unfold MachEv.resolveLocal at u
      rw [if_neg ne] at u
      obtain ⟨rfl, -, hret, hexc⟩ := u
      exact ⟨hret, _, trs, g, htr, hsrc, hexc⟩
    | raise e evs c =>
      obtain ⟨trs, g, htr, hsrc⟩ := fails m₀ f₀ rfl rfl _ _ _ hu
      rw [hu] at u
      obtain ⟨rfl, -, hret, hexc⟩ := u
      exact ⟨hret, e, trs, g, htr, hsrc, hexc⟩
  · have no : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f) := fun a f h => atoms ⟨a, f, h⟩
    obtain ⟨trs, g, htr, hsrc⟩ := bad no
    simp only [MachEv.RowSem.holds] at hS
    obtain ⟨vm', vf', rm', rf', hS⟩ := hS
    obtain rfl : vm = vm' := FullRepr.functional rm rm'
    obtain rfl : vf = vf' := FullRepr.functional rf rf'
    split at hS
    · exact absurd ⟨rfl, rfl⟩ (no _ _)
    · obtain ⟨rfl, -, hret, hexc⟩ := hS
      exact ⟨hret, badarg, trs, g, htr, hsrc, hexc⟩

end BeamcProofs.RouteB.Checker.ApplyMfaRaise
