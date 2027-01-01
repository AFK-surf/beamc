import BeamcProofs.RouteB.Checker.ApplyFunRaise
import BeamcProofs.RouteB.Checker.ApplyMfaReturn

/-!
# A closure call that comes back (`APPLY-VIA-CALLFUN-MACH`; the nonzero answers of `RowSem.applyFun`)

Twin of `ApplyMfaReturn` for `CallRt ApplyFun`: what does not answer `0` (`ApplyFunRaise`) ran a builtin and answers
`beamc_xret`, or answers an x-entry (an export's, or a local fun's), after unwrapping `fun erlang:apply/2,3` when the
callee is one (`ApplyFunRow.funUnwrap`):

* `fun_answer`: the row's side, the three cases;
* `funRow_leaves`, `funRow_both`, `funRow_entered`: the source at its `TailCallFun` (`BifVals.FunRow`);
* `callFunRow_lands`, `callFunRow_both`, `callFunRow_entered`: the source at its `CallFun` (`BifVals.CallFunRow`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ApplyFunReturn

open BeamcProofs.CertCheck.BifReturn (BifBack leaves_of_return)
open BeamcProofs.CertCheck.BifVals (CallFunRow FunRow)
open BeamcProofs.CertCheck.CutWalk (CutCtx SrcGone SrcRet)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.ApplyFunRaise (callFunRow_step funRow_step)
open BeamcProofs.RouteB.Checker.ApplyFunRow
open BeamcProofs.RouteB.Checker.ApplyMfaReturn (applyCont)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.LeftArm (TailStep)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr xWord ctxWord)
open BeamcProofs.Spec FullMachine FullSsa

variable {World : Type}

/-! ## The row's side -/

/-- **A closure call that did not answer `0`**: of what `funUnwrap` produces, it ran an admitted builtin, found the
export, or found the code of the local fun. -/
theorem fun_answer {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyFun exportOf) s tr w₁ s') {vf : FullVal}
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 1) vf) {vs : List FullVal}
    (arity : (arch.arg s.m 2).toNat = vs.length)
    (repr : ArgsRepr (heapView arch prog s) ((List.range vs.length).map fun i => xWord abi s i) vs)
    (value : s'.m.regs arch.retReg ≠ 0) :
    (∃ a f xs evs c, funUnwrap prog.isApply vf vs = .call a f xs evs c ∧
        F0Builtin (prog.atomName a) (prog.atomName f) xs.length ∧ s'.m.regs arch.retReg = prog.xret ∧
        ∃ argWord v, BifBack arch prog runtime s s' tr w₁ argWord (ctxWord abi s' (.xReg 0)) a f xs.length xs v) ∨
      (tr = [] ∧ w₁ = s.proc.world ∧
        ((∃ a f xs evs c, funUnwrap prog.isApply vf vs = .call a f xs evs c ∧
            ¬ F0Builtin (prog.atomName a) (prog.atomName f) xs.length ∧
            exportOf a f xs.length = some (s'.m.regs arch.retReg) ∧
            ArgsRepr (heapView arch prog s') ((List.range xs.length).map fun i => xWord abi s' i) xs) ∨
          (∃ fv m index caps xs evs c, funUnwrap prog.isApply vf vs =
              .localFun fv m index xs.length caps xs evs c ∧
            Shown (heapView arch prog s) fv ∧
            ∃ fn, prog.modAtom fn = m ∧ prog.funIndexAt fn = some index ∧
              prog.funcAt (s'.m.regs arch.retReg) = some fn ∧
              ArgsRepr (heapView arch prog s') ((List.range (xs ++ caps).length).map fun i => xWord abi s' i)
                (xs ++ caps)))) := by
  have u := resolveUnwrapped_of_applyFun h rf arity repr
  have sh := funUnwrap_shown prog.isApply ⟨_, rf⟩ (shown_of_args repr)
  cases hu : funUnwrap prog.isApply vf vs with
  | call a f xs evs c =>
    rw [hu] at u sh
    obtain ⟨byName, -, u⟩ := u
    by_cases adm : F0Builtin (prog.atomName a) (prog.atomName f) xs.length
    · rw [if_pos (Or.inl adm)] at u
      obtain ⟨outcome, call, step, out⟩ := u
      cases outcome with
      | raised e => exact absurd out.1 value
      | returned v =>
        obtain ⟨argWord, same⟩ := words_of_shown sh
        exact .inl ⟨a, f, xs, evs, c, rfl, adm, out.1, argWord, v, ⟨rfl, call, same, step, out.2⟩⟩
    · rw [if_neg fun hb => adm (hb.elim id byName)] at u
      cases he : exportOf a f xs.length with
      | none =>
        rw [he] at u
        exact absurd u.2.2.1 value
      | some entry =>
        rw [he] at u
        obtain ⟨h1, h2, h3, h4⟩ := u
        exact .inr ⟨h1, h2, .inl ⟨a, f, xs, evs, c, rfl, adm, by rw [h3]; exact he, h4⟩⟩
  | localFun fv m index n caps xs evs c =>
    rw [hu] at u sh
    obtain ⟨rfl, shown, -⟩ := sh
    simp only [MachEv.resolveUnwrapped, MachEv.resolveLocal] at u
    split at u
    · rename_i len
      subst len
      split at u
      · exact absurd u.2.2.1 value
      · obtain ⟨h1, h2, fn, h3, h4, h5, h6⟩ := u
        exact .inr ⟨h1, h2, .inr ⟨.fn (.local m index xs.length) caps, m, index, caps, xs, evs, c, rfl, shown,
          fn, h3, h4, h5, by rw [List.length_append]; exact h6⟩⟩
    · exact absurd u.2.2.1 value
  | raise e evs c =>
    rw [hu] at u
    obtain ⟨-, -, h0, -⟩ := u
    exact absurd h0 value

/-! ## The source's step -/

section Source
variable {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
  {fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vf : FullVal} {vs : List FullVal}
  {c₀ : Nat} {evs₀ : Trace} {xs : List FullVal}

/-- **A builtin that returns `v`**: the source's step returns it from the function, with the builtin's events. -/
theorem funRow_leaves {a f : Nat} (row : FunRow X σ b sb fn us vf vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ xs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .returned v) :
    SrcGone X σ v ∧ ∃ pr, Called X.runtime σ { σ with process := pr } a f xs ∧
      TailStep X σ pr (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped (funRow_step row md) notLegacy
  have hs : FullSsa.step X.runtime X.code σ =
      ((returnValue ({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World)
        v).prepend tb).prepend trs := by
    rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  obtain ⟨gone, out⟩ := leaves_of_return safe her hs
  exact ⟨gone, { (σ.charge X.runtime 1).2.process with world := w }, ⟨by rw [hb], c2, c3⟩,
    out.imp_right fun ⟨h, evs, h1, h2⟩ => ⟨h, evs, v, h1, h2⟩⟩

/-- **A builtin's call that came back, on both sides** (`ApplyMfaReturn.applyRow_both` at a `TailCallFun`). -/
theorem funRow_both {a f : Nat} {σt σt' : MachEv.State World}
    (row : FunRow X σ b sb fn us vf vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm a f arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) xs) :
    ∃ pr, (∃ v, SrcGone X σ v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ ∧
        LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      Called X.runtime σ { σ with process := pr } a f xs ∧ TailStep X σ pr tr := by
  obtain ⟨-, _, apart, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fa adm apart (hmod.trans md.symm) same
  obtain ⟨gone, pr, called, out⟩ := funRow_leaves row md safe notLegacy unwraps builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world) (by rw [st, ans]), st]
  rw [e] at out
  exact ⟨pr, ⟨v, gone, safe, back.word⟩, called, out⟩

/-- **`funRow_both` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path). -/
theorem funRow_both_sync {a f : Nat} {σt σt' : MachEv.State World}
    (row : FunRow X σ b sb fn us vf vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    (sameWorld : σ.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) xs) :
    ∃ pr, (∃ v, SrcGone X σ v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ ∧
        LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      Called X.runtime σ { σ with process := pr } a f xs ∧ TailStep X σ pr tr := by
  have heq : xs = args := BeamcProofs.CertCheck.WorldAhead.argsRepr_functional same back.repr
  have st := back.step
  rw [← sameWorld, hmod.trans md.symm, ← heq] at st
  have ans : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .returned v := by rw [st]
  obtain ⟨gone, pr, called, out⟩ := funRow_leaves row md safe notLegacy unwraps builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 = tr := by rw [st]
  rw [e] at out
  exact ⟨pr, ⟨v, gone, safe, back.word⟩, called, out⟩

/-- **A closure call that enters a function** (`ys`: the arguments; a local fun's captures come after them). -/
theorem funRow_entered {a pc : Nat} {ys : List FullVal} (row : FunRow X σ b sb fn us vf vs)
    (md : σ.currentModule = X.m) (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (enters : ∀ (s : State World) (mode : CallMode),
      run X.runtime X.code.exports X.code.funs s mode (funUnwrap X.runtime.isApply vf vs) =
        enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ = .next evs (entered X.runtime σ a pc ys) := by
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped (funRow_step row md) notLegacy
  refine ⟨trs ++ [], by rw [List.append_nil]; exact her, ?_⟩
  rw [h0, enters]
  rfl

variable {k : Nat} {dst : BeamcCore.Opt.ssa.ValId}

/-- **A builtin that returns `v` to a `CallFun`** (`ApplyMfaReturn.callApplyRow_lands`). -/
theorem callFunRow_lands {a f : Nat} (row : CallFunRow X σ b k sb dst fn us vf vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ xs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      SrcRet X.runtime X.code X.entry (.CallFun dst fn us none) σ σ' ∧ Called X.runtime σ σ' a f xs ∧
      σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = σ.frame.handlers ∧ σ'.frame.caught = σ.frame.caught := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped (callFunRow_step row md) notLegacy
  have hs : FullSsa.step X.runtime X.code σ = .next (trs ++ (tb ++ []))
      (({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ.frame.regs.write (slot X.entry dst) v)) := by
    rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  refine ⟨_, _, hs, ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, ?_, by intro _ _ _; nofun, by intro _ _ _; nofun⟩, ⟨by rw [hb]; rfl, c2, c3⟩, ?_, ?_, rfl, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, rfl⟩
  · exact BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · simp [State.withRegs, RegFile.write]
  · rw [List.append_nil, eraseInternalEvents_append, her, List.nil_append]

/-- **A builtin's call that came back, on both sides** (`ApplyMfaReturn.callApplyRow_both`). -/
theorem callFunRow_both {a f : Nat} {σt σt' : MachEv.State World}
    (row : CallFunRow X σ b k sb dst fn us vf vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm a f arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) xs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallFun dst fn us none) σ σ' ∧ Called X.runtime σ σ' a f xs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers ∧ σ'.frame.caught = σ.frame.caught := by
  obtain ⟨-, _, apart, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fa adm apart (hmod.trans md.symm) same
  obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6⟩ := callFunRow_lands row md safe notLegacy unwraps builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world) (by rw [st, ans]), st]
  exact ⟨tr', σ', h1, h2, h3, ⟨v, h4, back.word⟩, by rw [h5, e], h6⟩

/-- **`callFunRow_both` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path). -/
theorem callFunRow_both_sync {a f : Nat} {σt σt' : MachEv.State World}
    (row : CallFunRow X σ b k sb dst fn us vf vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (unwraps : funUnwrap X.runtime.isApply vf vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    (sameWorld : σ.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) xs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallFun dst fn us none) σ σ' ∧ Called X.runtime σ σ' a f xs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers ∧ σ'.frame.caught = σ.frame.caught := by
  have heq : xs = args := BeamcProofs.CertCheck.WorldAhead.argsRepr_functional same back.repr
  have st := back.step
  rw [← sameWorld, hmod.trans md.symm, ← heq] at st
  have ans : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .returned v := by rw [st]
  obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6⟩ := callFunRow_lands row md safe notLegacy unwraps builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 = tr := by rw [st]
  exact ⟨tr', σ', h1, h2, h3, ⟨v, h4, back.word⟩, by rw [h5, e], h6⟩

/-- **A call from a `CallFun` that enters a function** (`funRow_entered`): the caller's frame is kept. -/
theorem callFunRow_entered {a pc : Nat} {ys : List FullVal} (row : CallFunRow X σ b k sb dst fn us vf vs)
    (md : σ.currentModule = X.m) (notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps)
    (enters : ∀ (s : State World) (mode : CallMode),
      run X.runtime X.code.exports X.code.funs s mode (funUnwrap X.runtime.isApply vf vs) =
        enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ =
        .next evs (entered X.runtime { σ with stack := applyCont σ (slot X.entry dst) :: σ.stack } a pc ys) := by
  obtain ⟨trs, her, h0⟩ := funStep_unwrapped (callFunRow_step row md) notLegacy
  refine ⟨trs ++ [], by rw [List.append_nil]; exact her, ?_⟩
  rw [h0, enters]
  rfl

end Source

end BeamcProofs.RouteB.Checker.ApplyFunReturn
