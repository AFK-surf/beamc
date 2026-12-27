import BeamcProofs.RouteB.Checker.ApplyMfaRaise
import BeamcProofs.RouteB.Checker.LeftArm

/-!
# A dynamic apply that comes back (TAIL-APPLY-RUN; the nonzero answers of `applyMfa .terms`)

`CallRt ApplyMfa` that does not answer `0` (`ApplyMfaRaise`) ran a builtin and answers `beamc_xret`, the result in
`x_regs[0]`, or answers the x-entry of an exported function, the arguments kept:

* `terms_answer`: the row's side, both cases;
* `applyRow_both`: the source at its `TailCallApply` (`BifVals.ApplyRow`) returns the builtin's result, the twin of
  `BifReturn.tailBif_both`;
* `applyRow_entered`: it enters the exported function with the arguments;
* `callApplyRow_both`, `callApplyRow_entered`: the same at its `CallApply` (`BifVals.CallApplyRow`): the builtin's
  result is in the destination at the next row, the exported function is entered with the caller's frame kept;
* `tailW_xret`, `tailW_entered`: what the answer must be for the step the source owes (`CutWhole.TailW`), in each case.

The consumer is `RtcallArm.Answered`'s second case at an `ApplyMfa` call.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ApplyMfaReturn

open BeamcProofs.CertCheck.BifReturn (BifBack resolve_back leaves_of_return)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow)
open BeamcProofs.CertCheck.CutWalk (AtApply CutCtx SrcGone SrcRet)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (charge_erase entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.ApplyMfaRaise (apply_atoms applyRow_step callApplyRow_step)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.LeftArm (TailStep gone_low)
open BeamcProofs.RouteB.Checker.RetArm (low_next)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr xWord ctxWord)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Top

variable {World : Type}

/-! ## The row's side -/

/-- **The resolver of terms that did not answer `0`**: both terms are atoms, and it ran the builtin they name or found
the export they name (a builtin with argument rows runs only if its name is admitted, `MachEv.argRowsByName`). `vm`,
`vf`: the values of C arguments 1 and 2; the count is not that of `erlang:apply/2,3`. -/
theorem terms_answer {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {vm vf : FullVal}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) vm)
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) vf) {n : Nat} (arity : (arch.arg s.m 3).toNat = n)
    (small : n < abi.xMax) (n2 : n ≠ 2) (n3 : n ≠ 3) (value : s'.m.regs arch.retReg ≠ 0) :
    ∃ a f, vm = .atom a ∧ vf = .atom f ∧
      ((F0Builtin (prog.atomName a) (prog.atomName f) n ∧ s'.m.regs arch.retReg = prog.xret ∧ ∃ us v,
          BifBack arch prog runtime s s' tr w₁ (fun i => xWord abi s i) (ctxWord abi s' (.xReg 0)) a f n us v) ∨
        (¬ F0Builtin (prog.atomName a) (prog.atomName f) n ∧ tr = [] ∧ w₁ = s.proc.world ∧
          exportOf a f n = some (s'.m.regs arch.retReg) ∧
          ∀ i < n, ∀ v, FullRepr (heapView arch prog s) (xWord abi s i) v →
            FullRepr (heapView arch prog s') (xWord abi s' i) v)) := by
  simp only [MachEv.RowSem.holds, arity] at h
  obtain ⟨vm', vf', rm', rf', h⟩ := h
  obtain rfl : vm = vm' := FullRepr.functional rm rm'
  obtain rfl : vf = vf' := FullRepr.functional rf rf'
  split at h
  · rename_i a f
    rw [if_pos small, if_neg (by rw [prog.isApply_arity a f n2 n3]; exact Bool.false_ne_true)] at h
    obtain ⟨byName, h⟩ := h
    refine ⟨a, f, rfl, rfl, ?_⟩
    by_cases adm : F0Builtin (prog.atomName a) (prog.atomName f) n
    · obtain ⟨us, v, ret, back⟩ := resolve_back h adm value
      exact .inl ⟨adm, ret, us, v, back⟩
    · obtain ⟨-, -, h⟩ := h
      rw [if_neg fun hb => adm (hb.elim id byName)] at h
      cases he : exportOf a f n with
      | none =>
        rw [he] at h
        exact absurd h.2.2.1 value
      | some entry =>
        rw [he] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact .inr ⟨adm, h1, h2, by rw [h3], h4⟩
  · exact absurd h.2.2.1 value

/-! ## The source's step -/

section Source
variable {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
  {m fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vm vf : FullVal} {vs : List FullVal}

/-- **A builtin that returns `v`**: the source's step returns it from the function, with the builtin's events. `pr`:
the process after the call. -/
theorem applyRow_leaves {a f : Nat} (row : ApplyRow X σ b sb m fn us (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notApply : X.runtime.isApply a f vs.length = false) (builtin : X.code.exports a f vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule a f vs).1 = .returned v) :
    SrcGone X σ v ∧ ∃ pr, Called X.runtime σ { σ with process := pr } a f vs ∧
      TailStep X σ pr (X.runtime.bifStep σ.process.world σ.currentModule a f vs).2.2 := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f vs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f vs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  have hs : FullSsa.step X.runtime X.code σ =
      ((returnValue ({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World)
        v).prepend tb).prepend ((σ.charge X.runtime 1).1 ++ [.evApply a f vs]) := by
    rw [show FullSsa.step X.runtime X.code σ = _ from applyRow_step row md, apply_atoms,
      invokeExport_of_not_apply _ _ _ _ _ notApply]
    simp only [invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    show TracedStep.prepend _ (TracedStep.prepend _ (TracedStep.prepend tb (returnValue
      ({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World) v))) = _
    cases returnValue ({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World) v <;>
      simp only [TracedStep.prepend, List.append_assoc]
  obtain ⟨gone, out⟩ := leaves_of_return safe (by
    rw [eraseInternalEvents_append, charge_erase σ 1]
    rfl) hs
  exact ⟨gone, { (σ.charge X.runtime 1).2.process with world := w }, ⟨by rw [hb], c2, c3⟩,
    out.imp_right fun ⟨h, evs, h1, h2⟩ => ⟨h, evs, v, h1, h2⟩⟩

/-- **A builtin's call that came back, on both sides** (`BifReturn.tailBif_both` at a `TailCallApply`): the source's
step returns a value the machine's result word represents, with the events the machine's call showed. -/
theorem applyRow_both {a f : Nat} {σt σt' : MachEv.State World}
    (row : ApplyRow X σ b sb m fn us (.atom a) (.atom f) vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notApply : X.runtime.isApply a f vs.length = false) (builtin : X.code.exports a f vs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    {admitted : Nat → Nat → Nat → Prop} (fl : X.runtime.FetchLocal admitted) (adm : admitted a f arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ pr, (∃ v, SrcGone X σ v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ ∧
        LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      Called X.runtime σ { σ with process := pr } a f vs ∧ TailStep X σ pr tr := by
  obtain ⟨-, _, fetches, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fl adm fetches (hmod.trans md.symm) same
  obtain ⟨gone, pr, called, out⟩ := applyRow_leaves row md safe notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f vs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world) (by rw [st, ans]), st]
  rw [e] at out
  exact ⟨pr, ⟨v, gone, safe, back.word⟩, called, out⟩

/-- **An exported function**: the source's step enters it with the arguments, in the place of the running one, and
shows no event. -/
theorem applyRow_entered {a f pc : Nat} (row : ApplyRow X σ b sb m fn us (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (notApply : X.runtime.isApply a f vs.length = false)
    (function : X.code.exports a f vs.length = .function pc) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ = .next evs (entered X.runtime σ a pc vs) := by
  refine ⟨(σ.charge X.runtime 1).1 ++ ([.evApply a f vs] ++ []), ?_, ?_⟩
  · rw [eraseInternalEvents_append, charge_erase σ 1]
    rfl
  · rw [show FullSsa.step X.runtime X.code σ = _ from applyRow_step row md, apply_atoms,
      invokeExport_of_not_apply _ _ _ _ _ notApply]
    simp only [invokeResolved, function]
    rfl

variable {k : Nat} {dst : BeamcCore.Opt.ssa.ValId}

/-- **A builtin that returns `v` to a `CallApply`** (`BifReturn.callBif_lands`): the source lands at the next row with
the answer in the destination. -/
theorem callApplyRow_lands {a f : Nat} (row : CallApplyRow X σ b k sb dst m fn us (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notApply : X.runtime.isApply a f vs.length = false) (builtin : X.code.exports a f vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule a f vs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      SrcRet X.runtime X.code X.entry (.CallApply dst m fn us none) σ σ' ∧ Called X.runtime σ σ' a f vs ∧
      σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f vs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = σ.frame.handlers := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f vs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f vs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  have hs : FullSsa.step X.runtime X.code σ = .next ((σ.charge X.runtime 1).1 ++ ([.evApply a f vs] ++ (tb ++ [])))
      (({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ.frame.regs.write (slot X.entry dst) v)) := by
    rw [show FullSsa.step X.runtime X.code σ = _ from callApplyRow_step row md, apply_atoms,
      invokeExport_of_not_apply _ _ _ _ _ notApply]
    simp only [invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  refine ⟨_, _, hs, ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, ?_⟩, ⟨by rw [hb]; rfl, c2, c3⟩, ?_, ?_, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, rfl, fun _ _ _ _ h => by cases h⟩
  · exact BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · simp [State.withRegs, RegFile.write]
  · rw [List.append_nil, eraseInternalEvents_append, eraseInternalEvents_append, charge_erase σ 1]
    rfl

/-- **A builtin's call that came back, on both sides** (`BifReturn.callBif_both` at a `CallApply`). -/
theorem callApplyRow_both {a f : Nat} {σt σt' : MachEv.State World}
    (row : CallApplyRow X σ b k sb dst m fn us (.atom a) (.atom f) vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notApply : X.runtime.isApply a f vs.length = false) (builtin : X.code.exports a f vs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    {admitted : Nat → Nat → Nat → Prop} (fl : X.runtime.FetchLocal admitted) (adm : admitted a f arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallApply dst m fn us none) σ σ' ∧ Called X.runtime σ σ' a f vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers := by
  obtain ⟨-, _, fetches, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fl adm fetches (hmod.trans md.symm) same
  obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6⟩ := callApplyRow_lands row md safe notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f vs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world) (by rw [st, ans]), st]
  exact ⟨tr', σ', h1, h2, h3, ⟨v, h4, back.word⟩, by rw [h5, e], h6⟩

/-- **What the source pushes at a dynamic apply that calls**: its frame at the next row, which takes the answer in the
destination's slot. -/
def applyCont (s : State World) (dst : Nat) : Continuation := ⟨s.advance.frame, dst, none, none⟩

/-- **An exported function called from a `CallApply`**: the source's step enters it with the arguments, the caller's
frame kept, and shows no event. -/
theorem callApplyRow_entered {a f pc : Nat} (row : CallApplyRow X σ b k sb dst m fn us (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (notApply : X.runtime.isApply a f vs.length = false)
    (function : X.code.exports a f vs.length = .function pc) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ =
        .next evs (entered X.runtime { σ with stack := applyCont σ (slot X.entry dst) :: σ.stack } a pc vs) := by
  refine ⟨(σ.charge X.runtime 1).1 ++ ([.evApply a f vs] ++ []), ?_, ?_⟩
  · rw [eraseInternalEvents_append, charge_erase σ 1]
    rfl
  · rw [show FullSsa.step X.runtime X.code σ = _ from callApplyRow_step row md, apply_atoms,
      invokeExport_of_not_apply _ _ _ _ _ notApply]
    simp only [invokeResolved, function]
    rfl

end Source

/-! ## The answer the owed step needs -/

section Exit
variable {P : WProg World} {mabi : MachEv.Abi} {g : Nat} {σ : State World} {σt : MachEv.State World}

/-- **The owed step returns**: the resolver ran a builtin and answered `beamc_xret`. -/
theorem tailW_xret (Sh : P.Shared) (hg : g < P.nfun) {v : FullVal} (gone : SrcGone (P.X g) σ v)
    (exit : AtTailExit P σt) (ret : σt.m.regs P.arch.retReg = P.prog.xret) : TailW P mabi σ σt :=
  ⟨fun _ _ _ _ h => absurd h (gone_low Sh hg gone), fun _ => ⟨exit, .inr ret⟩⟩

/-- The function an entry's state is of, and its arguments. -/
theorem entered_inj {runtime : Runtime World} {m m' pc pc' : Nat} {vs vs' : List FullVal}
    (h : entered runtime σ m pc vs = entered runtime σ m' pc' vs') : m = m' ∧ pc = pc' ∧ vs = vs' := by
  have hp : (⟨m, pc⟩ : Point) = ⟨m', pc'⟩ := congrArg (fun s : State World => s.frame.point) h
  have hr : (fun n => vs[n]?) = fun n => vs'[n]? := congrArg (fun s : State World => s.frame.regs) h
  cases hp
  exact ⟨rfl, rfl, List.ext_getElem? fun n => congrFun hr n⟩

/-- **The owed step enters an exported function**: the machine is about to enter it with the same arguments. -/
theorem tailW_entered (Sh : P.Shared) (hg : g < P.nfun) {evs : Trace} {m pc : Nat} {vs : List FullVal}
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ = .next evs (entered (P.X g).runtime σ m pc vs))
    (enter : EnterW P mabi σt m pc vs) : TailW P mabi σ σt := by
  have hl := low_next Sh hg step
  rw [(Sh g hg).2.2.2.1] at hl
  refine ⟨fun evs' m' pc' vs' h => ?_, fun _ => ⟨enter.1, .inl ⟨_, _, _, _, hl⟩⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := entered_inj (TracedStep.next.inj (hl.symm.trans h)).2
  exact enter

end Exit

end BeamcProofs.RouteB.Checker.ApplyMfaReturn
