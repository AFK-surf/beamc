import BeamcProofs.RouteB.Checker.ApplyMfaRaise
import BeamcProofs.RouteB.Checker.LeftArm

/-!
# A dynamic apply that comes back (TAIL-APPLY-RUN; the nonzero answers of `applyMfa .terms`)

`CallRt ApplyMfa` that does not answer `0` (`ApplyMfaRaise`) ran a builtin and answers `beamc_xret`, the result in
`x_regs[0]`, or answers an x-entry, the callee's arguments in the x registers: an exported function's, or a local fun's
where `erlang:apply/2` was given one. What is called is what the source unwraps the call to (`unwrapApply`; the call
itself, off `erlang:apply/2,3`):

* `terms_answer`: the row's side, the three cases;
* `applyRow_both`: the source at its `TailCallApply` (`BifVals.ApplyRow`) returns the builtin's result, the twin of
  `BifReturn.tailBif_both`;
* `applyRow_entered`: it enters the function the unwrapped call names (`ApplyUnwrapRow.run_function`, `run_local`);
* `callApplyRow_both`, `callApplyRow_entered`: the same at its `CallApply` (`BifVals.CallApplyRow`): the builtin's
  result is in the destination at the next row, the function is entered with the caller's frame kept;
* `tailW_xret`, `tailW_entered`: what the answer must be for the step the source owes (`CutWhole.TailW`), in each case.

The consumer is `RtcallArm.Answered`'s second case at an `ApplyMfa` call.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ApplyMfaReturn

open BeamcProofs.CertCheck.BifReturn (BifBack leaves_of_return)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow CallBifApplyRow)
open BeamcProofs.CertCheck.CutWalk (AtApply CutCtx SrcGone SrcRet)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.ApplyMfaRaise (applyRow_step callApplyRow_step)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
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

/-- **The resolver of terms that did not answer `0`**: both terms are atoms, and of what their call unwraps to it ran the
builtin (one with argument rows runs only if its name is admitted, `MachEv.argRowsByName`), found the export, or found
the code of the local fun. `vm`, `vf`: the values of C arguments 1 and 2; `vs`: the arguments. -/
theorem terms_answer {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {vm vf : FullVal}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) vm)
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) vf) {vs : List FullVal}
    (arity : (arch.arg s.m 3).toNat = vs.length) (small : vs.length < abi.xMax)
    (repr : ArgsRepr (heapView arch prog s) ((List.range vs.length).map fun i => xWord abi s i) vs)
    (value : s'.m.regs arch.retReg ≠ 0) :
    ∃ m₀ f₀, vm = .atom m₀ ∧ vf = .atom f₀ ∧
      ((∃ a f xs evs c, unwrapApplyBy prog.isApply m₀ f₀ vs = .call a f xs evs c ∧
          F0Builtin (prog.atomName a) (prog.atomName f) xs.length ∧ s'.m.regs arch.retReg = prog.xret ∧
          ∃ argWord v, BifBack arch prog runtime s s' tr w₁ argWord (ctxWord abi s' (.xReg 0)) a f xs.length xs v) ∨
        (tr = [] ∧ w₁ = s.proc.world ∧
          ((∃ a f xs evs c, unwrapApplyBy prog.isApply m₀ f₀ vs = .call a f xs evs c ∧
              ¬ F0Builtin (prog.atomName a) (prog.atomName f) xs.length ∧
              exportOf a f xs.length = some (s'.m.regs arch.retReg) ∧
              ArgsRepr (heapView arch prog s') ((List.range xs.length).map fun i => xWord abi s' i) xs) ∨
            (∃ m index caps xs evs c, unwrapApplyBy prog.isApply m₀ f₀ vs =
                .localFun (.fn (.local m index xs.length) caps) m index xs.length caps xs evs c ∧
              Shown (heapView arch prog s) (.fn (.local m index xs.length) caps) ∧
              ∃ fn, prog.modAtom fn = m ∧ prog.funIndexAt fn = some index ∧
                prog.funcAt (s'.m.regs arch.retReg) = some fn ∧
                ArgsRepr (heapView arch prog s') ((List.range (xs ++ caps).length).map fun i => xWord abi s' i)
                  (xs ++ caps))))) := by
  have hh := h
  simp only [MachEv.RowSem.holds] at h
  obtain ⟨vm', vf', rm', rf', h⟩ := h
  obtain rfl : vm = vm' := FullRepr.functional rm rm'
  obtain rfl : vf = vf' := FullRepr.functional rf rf'
  split at h
  swap
  · exact absurd h.2.2.1 value
  rename_i m₀ f₀
  refine ⟨m₀, f₀, rfl, rfl, ?_⟩
  have u := resolveUnwrapped_of_terms hh rm rf arity small repr
  have sh := unwrapped_shown prog.isApply m₀ f₀ (shown_of_args repr)
  cases hu : unwrapApplyBy prog.isApply m₀ f₀ vs with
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
        exact .inr ⟨h1, h2, .inr ⟨m, index, caps, xs, evs, c, rfl, shown, fn, h3, h4, h5,
          by rw [List.length_append]; exact h6⟩⟩
    · exact absurd u.2.2.1 value
  | raise e evs c =>
    rw [hu] at u
    obtain ⟨-, -, h0, -⟩ := u
    exact absurd h0 value

/-! ## The source's step -/

section Source
variable {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
  {m fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vm vf : FullVal} {vs : List FullVal}
  {m₀ f₀ c₀ : Nat} {evs₀ : Trace} {xs : List FullVal}

/-! `m₀`, `f₀`, `vs`: what the row calls; `a`, `f`, `xs`: what that unwraps to (`unwrapApply`; itself, off
`erlang:apply/2,3`). -/

/-- **A builtin that returns `v`**: the source's step returns it from the function, with the builtin's events. `pr`:
the process after the call. -/
theorem applyRow_leaves {a f : Nat} (row : ApplyRow X σ b sb m fn us (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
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
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped (applyRow_step row md)
  have hs : FullSsa.step X.runtime X.code σ =
      ((returnValue ({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World)
        v).prepend tb).prepend trs := by
    rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  obtain ⟨gone, out⟩ := leaves_of_return safe her hs
  exact ⟨gone, { (σ.charge X.runtime 1).2.process with world := w }, ⟨by rw [hb], c2, c3⟩,
    out.imp_right fun ⟨h, evs, h1, h2⟩ => ⟨h, evs, v, h1, h2⟩⟩

/-- **A builtin's call that came back, on both sides** (`BifReturn.tailBif_both` at a `TailCallApply`): the source's
step returns a value the machine's result word represents, with the events the machine's call showed. -/
theorem applyRow_both {a f : Nat} {σt σt' : MachEv.State World}
    (row : ApplyRow X σ b sb m fn us (.atom m₀) (.atom f₀) vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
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
  obtain ⟨gone, pr, called, out⟩ := applyRow_leaves row md safe unwraps builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world) (by rw [st, ans]), st]
  rw [e] at out
  exact ⟨pr, ⟨v, gone, safe, back.word⟩, called, out⟩

/-- **A call that enters a function** (`ys`: the arguments; a local fun's captures come after them): the source's step
enters it in the place of the running one, and shows no event. -/
theorem applyRow_entered {a pc : Nat} {ys : List FullVal} (row : ApplyRow X σ b sb m fn us (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m) (enters : ∀ (s : State World) (mode : CallMode),
      run X.runtime X.code.exports X.code.funs s mode (unwrapApply X.runtime m₀ f₀ vs) = enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ = .next evs (entered X.runtime σ a pc ys) := by
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped (applyRow_step row md)
  refine ⟨trs ++ [], by rw [List.append_nil]; exact her, ?_⟩
  rw [h0, enters]
  rfl

variable {k : Nat} {dst : BeamcCore.Opt.ssa.ValId}

/-- **A builtin that returns `v` to a `CallApply`** (`BifReturn.callBif_lands`): the source lands at the next row with
the answer in the destination. -/
theorem callApplyRow_lands {a f : Nat} (row : CallApplyRow X σ b k sb dst m fn us (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ xs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      SrcRet X.runtime X.code X.entry (.CallApply dst m fn us none) σ σ' ∧ Called X.runtime σ σ' a f xs ∧
      σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = σ.frame.handlers := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped (callApplyRow_step row md)
  have hs : FullSsa.step X.runtime X.code σ = .next (trs ++ (tb ++ []))
      (({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ.frame.regs.write (slot X.entry dst) v)) := by
    rw [h0, unwraps]
    simp only [run, invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  refine ⟨_, _, hs, ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, ?_, by intro _ _ _; nofun, by intro _ _ _; nofun⟩, ⟨by rw [hb]; rfl, c2, c3⟩, ?_, ?_, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, rfl⟩
  · exact BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · simp [State.withRegs, RegFile.write]
  · rw [List.append_nil, eraseInternalEvents_append, her, List.nil_append]

/-- **A builtin's call that came back, on both sides** (`BifReturn.callBif_both` at a `CallApply`). -/
theorem callApplyRow_both {a f : Nat} {σt σt' : MachEv.State World}
    (row : CallApplyRow X σ b k sb dst m fn us (.atom m₀) (.atom f₀) vs) (md : σ.currentModule = X.m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs₀ c₀) (builtin : X.code.exports a f xs.length = .builtin)
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {args : List FullVal}
    {v : FullVal} (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret a f arity args v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm a f arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) xs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallApply dst m fn us none) σ σ' ∧ Called X.runtime σ σ' a f xs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers := by
  obtain ⟨-, _, apart, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fa adm apart (hmod.trans md.symm) same
  obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6⟩ := callApplyRow_lands row md safe unwraps builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world) (by rw [st, ans]), st]
  exact ⟨tr', σ', h1, h2, h3, ⟨v, h4, back.word⟩, by rw [h5, e], h6⟩

/-- **What the source pushes at a dynamic apply that calls**: its frame at the next row, which takes the answer in the
destination's slot. -/
def applyCont (s : State World) (dst : Nat) : Continuation := ⟨s.advance.frame, dst, none, none⟩

/-- **What the source pushes at a call with an exception handler edge `h`.** -/
def applyContH (s : State World) (dst : Nat) (h : Option Nat) : Continuation := ⟨s.advance.frame, dst, h, none⟩

/-- **A call from a `CallApply` that enters a function** (`applyRow_entered`): the caller's frame is kept. -/
theorem callApplyRow_entered {a pc : Nat} {ys : List FullVal} (row : CallApplyRow X σ b k sb dst m fn us (.atom m₀) (.atom f₀) vs)
    (md : σ.currentModule = X.m) (enters : ∀ (s : State World) (mode : CallMode),
      run X.runtime X.code.exports X.code.funs s mode (unwrapApply X.runtime m₀ f₀ vs) = enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ =
        .next evs (entered X.runtime { σ with stack := applyCont σ (slot X.entry dst) :: σ.stack } a pc ys) := by
  obtain ⟨trs, her, h0⟩ := applyStep_unwrapped (callApplyRow_step row md)
  refine ⟨trs ++ [], by rw [List.append_nil]; exact her, ?_⟩
  rw [h0, enters]
  rfl

/-- **A builtin that returns `v` to a `CallBif` paired with a packed export `B_CALL_APPLY` barrier.** -/
theorem callBifApplyRow_lands {ma fa : U32} (row : CallBifApplyRow X σ b k sb dst ma fa us vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notApply : X.runtime.isApply ma.val fa.val vs.length = false)
    (builtin : X.code.exports ma.val fa.val vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule ma.val fa.val vs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst ma fa us none) σ σ' ∧ Called X.runtime σ σ' ma.val fa.val vs ∧
      σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule ma.val fa.val vs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = σ.frame.handlers := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule ma.val fa.val vs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule ma.val fa.val vs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  have hs : FullSsa.step X.runtime X.code σ = .next ((σ.charge X.runtime 1).1 ++ (tb ++ []))
      (({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ.frame.regs.write (slot X.entry dst) v)) := by
    rw [BeamcProofs.RouteB.Checker.ApplyMfaRaise.callBifApplyRow_step row md]
    simp only [callExt, invokeExport, notApply, Bool.false_eq_true, ↓reduceIte,
      invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  refine ⟨_, _, hs, ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩, ⟨by rw [hb]; rfl, c2, c3⟩, ?_, ?_, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, rfl⟩
  · exact BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · simp [State.withRegs, RegFile.write]
  · rw [List.append_nil, eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ 1, List.nil_append]

/-- **A call from a `CallBif` paired with a packed export `B_CALL_APPLY` barrier that enters a function.** -/
theorem callBifApplyRow_entered {ma fa : U32} {a pc : Nat} {ys : List FullVal}
    (row : CallBifApplyRow X σ b k sb dst ma fa us vs) (md : σ.currentModule = X.m)
    (enters : ∀ (s : State World) (mode : CallMode),
      invokeExport X.runtime X.code.exports X.code.funs s ma.val fa.val vs mode = enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ =
        .next evs (entered X.runtime { σ with stack := applyCont σ (slot X.entry dst) :: σ.stack } a pc ys) := by
  refine ⟨(σ.charge X.runtime 1).1 ++ [], by rw [List.append_nil, BeamcProofs.CertCheck.TailVals.charge_erase σ 1], ?_⟩
  rw [BeamcProofs.RouteB.Checker.ApplyMfaRaise.callBifApplyRow_step row md]
  simp only [callExt, enters]
  rfl

/-- **A builtin that returns `v` to a `CallBif` with an exception edge paired with a packed export `B_CALL_APPLY`
trampoline barrier.** -/
theorem callBifApplyTrampRow_lands {ma fa : U32} {xt : BeamcCore.Opt.ssa.BlockId}
    (row : BeamcProofs.CertCheck.BifVals.CallBifApplyTrampRow X σ b k sb dst ma fa us xt vs)
    (md : σ.currentModule = X.m) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (notApply : X.runtime.isApply ma.val fa.val vs.length = false)
    (builtin : X.code.exports ma.val fa.val vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {v : FullVal}
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule ma.val fa.val vs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst ma fa us (some xt)) σ σ' ∧
      Called X.runtime σ σ' ma.val fa.val vs ∧
      σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr = eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule ma.val fa.val vs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = σ.frame.handlers := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule ma.val fa.val vs with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule ma.val fa.val vs =
      (.returned v, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  have hs : FullSsa.step X.runtime X.code σ = .next ((σ.charge X.runtime 1).1 ++ (tb ++ []))
      (({ σ with process := { (σ.charge X.runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ.frame.regs.write (slot X.entry dst) v)) := by
    rw [BeamcProofs.RouteB.Checker.ApplyMfaRaise.callBifApplyTrampRow_step row md]
    simp only [callExt, invokeExport, notApply, Bool.false_eq_true, ↓reduceIte,
      invokeResolved, builtin, show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    rfl
  refine ⟨_, _, hs, ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩,
    ⟨by rw [hb]; rfl, c2, c3⟩, ?_, ?_, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, rfl⟩
  · exact BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · simp [State.withRegs, RegFile.write]
  · rw [List.append_nil, eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ 1, List.nil_append]

/-- **A call from a `CallBif` with an exception edge paired with a packed export `B_CALL_APPLY` trampoline barrier
that enters a function.** -/
theorem callBifApplyTrampRow_entered {ma fa : U32} {xt : BeamcCore.Opt.ssa.BlockId} {a pc : Nat} {ys : List FullVal}
    (row : BeamcProofs.CertCheck.BifVals.CallBifApplyTrampRow X σ b k sb dst ma fa us xt vs)
    (md : σ.currentModule = X.m)
    (enters : ∀ (s : State World) (mode : CallMode),
      invokeExport X.runtime X.code.exports X.code.funs s ma.val fa.val vs mode = enterCall s ⟨a, pc⟩ ys mode) :
    ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ =
        .next evs (entered X.runtime { σ with stack := applyCont σ (slot X.entry dst) :: σ.stack } a pc ys) := by
  refine ⟨(σ.charge X.runtime 1).1 ++ [], by rw [List.append_nil, BeamcProofs.CertCheck.TailVals.charge_erase σ 1], ?_⟩
  rw [BeamcProofs.RouteB.Checker.ApplyMfaRaise.callBifApplyTrampRow_step row md]
  simp only [callExt, enters]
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

/-- **The owed step enters a function**: the machine is about to enter it with the same arguments. -/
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
