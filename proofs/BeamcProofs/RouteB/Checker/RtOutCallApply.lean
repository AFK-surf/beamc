import BeamcProofs.CertCheck.CallReturned
import BeamcProofs.RouteB.Checker.RtOutApplyMfa

/-!
# What a dynamic apply that is no tail call did, on the run (`StepFacts.out` at `ApplyMfa`; CALL-APPLY-RUN)

At a `.rtcall` step whose call is `CallRt ApplyMfa` with a resolver's ops after it (`CmpRI cret, 0; Jcc Eq;
CallInd cret`) the source is at the paired `CallApply` (`RtOutApplyMfa.apply_at`). The resolver

* answered `0`: `ResolverSite`, as at a tail call (`RtOutApplyMfa.apply_raised_site`);
* ran a builtin and answered `beamc_xret`: the `CallInd` comes straight back with the result (`RtOutResolver.went`), and
  the source is past its row, the result in the destination (`ApplyMfaReturn.callApplyRow_both`);
* found an export or a local fun's code: the `CallInd` enters it (`enter`; `RtOutApplyEnter.enter_function`).

`out_callApply` is `RtcallClause.RtOut` there.
-/

namespace BeamcProofs.RouteB.Checker.RtOutCallApply

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifReturn (BifBack)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow CallBifApplyRow bar_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead EffectAhead argsRepr_functional effect_of_call effect_of_quiet)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun
open BeamcProofs.RouteB.Checker.ApplyMfaRaise
open BeamcProofs.RouteB.Checker.ApplyMfaReturn
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (Kept SiteOk)
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.LeftArm (TailStep)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.RetArm (low_done)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa
open BeamcProofs.RouteB.Checker.RtOutResolver
open BeamcProofs.RouteB.Checker.RtOutRun
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr ctxWord heapView xWord xWord_lt)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

section ExtHelpers
variable {World : Type} {X : CutCtx World} {σ : State World} {vm vf : FullVal} {vs : List FullVal}

private def ExtStep (X : CutCtx World) (σ : State World) (vm vf : FullVal) (vs : List FullVal)
    (mode : CallMode) : Prop :=
  ApplyStep X σ vm vf vs mode ∨
    ∃ m f, vm = .atom m ∧ vf = .atom f ∧
      FullSsa.step X.runtime X.code σ = callExt X.runtime X.code.exports X.code.funs σ m f vs mode

private theorem ext_unwrapped {a f : Nat} {mode : CallMode} (step : ExtStep X σ (.atom a) (.atom f) vs mode) :
    ∃ trs, eraseInternalEvents trs = [] ∧
      FullSsa.step X.runtime X.code σ =
        TracedStep.prepend trs (BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run
          X.runtime X.code.exports X.code.funs (σ.charge X.runtime 1).2 mode
          (unwrapApply X.runtime a f vs)) := by
  rcases step with h | ⟨m', f', hm, hf, h⟩
  · exact BeamcProofs.RouteB.Checker.ApplyUnwrapRow.applyStep_unwrapped h
  · cases hm; cases hf
    refine ⟨(σ.charge X.runtime 1).1 ++ (unwrapApply X.runtime a f vs).events, ?_, ?_⟩
    · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ 1,
        BeamcProofs.RouteB.Checker.ApplyUnwrapRow.erase_unwrap (unwrapApply_events X.runtime a f vs)]
      rfl
    · rw [h]; unfold callExt; dsimp only
      rw [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped]
      cases BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run X.runtime X.code.exports X.code.funs
          (σ.charge X.runtime 1).2 mode (unwrapApply X.runtime a f vs) <;>
        simp only [TracedStep.prepend, List.append_assoc]

private theorem ext_badarg {mode : CallMode} (step : ExtStep X σ vm vf vs mode)
    (clear : σ.frame.handlers = []) (bad : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs badarg { σ with process := pr } := by
  rcases step with h | ⟨m, f, rfl, rfl, -⟩
  · exact apply_badarg h clear bad
  · exact absurd ⟨rfl, rfl⟩ (bad m f)

private theorem ext_ends_from {a f : Nat} {mode : CallMode} (step : ExtStep X σ (.atom a) (.atom f) vs mode)
    (clear : σ.frame.handlers = []) {e : Exception} (raises : ∀ s : State World,
      BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run X.runtime X.code.exports X.code.funs s mode
        (unwrapApply X.runtime a f vs) = s.raise e) :
    ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
  obtain ⟨trs, her, h0⟩ := ext_unwrapped step
  refine ⟨trs, (σ.charge X.runtime 1).2.process, her, ⟨c1, c2, c3, rfl, id, fun _ => id⟩,
    BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind ?_ clear⟩
  rw [h0, raises]
  simp [State.raise, State.charge, TracedStep.prepend]

private theorem ext_raised_from {m₀ f₀ a f c : Nat} {xs : List FullVal} {evs : Trace} {mode : CallMode}
    (step : ExtStep X σ (.atom m₀) (.atom f₀) vs mode) (clear : σ.frame.handlers = [])
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs c)
    (builtin : X.code.exports a f xs.length = .builtin) (plain : ∀ address, FullVal.matchCtx address ∉ xs)
    {e : Exception} (raised : (X.runtime.bifStep σ.process.world σ.currentModule a f xs).1 = .raised e) :
    ∃ trs pr, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.2 ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } ∧
      pr = { (σ.charge X.runtime 1).2.process with world := (X.runtime.bifStep σ.process.world σ.currentModule a f xs).2.1 } := by
  obtain ⟨c1, -, -, -⟩ := charge_keeps σ X.runtime 1
  rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o, w, tb⟩
  rw [hb] at raised; simp only at raised; subst raised
  have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
      (.raised e, { (σ.charge X.runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif; rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  obtain ⟨trs, her, h0⟩ := ext_unwrapped step
  refine ⟨trs ++ tb, { (σ.charge X.runtime 1).2.process with world := w },
    by simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, her],
    BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind ?_ clear, rfl⟩
  rw [h0, unwraps]
  simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, builtin,
    show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
  exact tprepend_prepend _ _ _

private theorem ext_ends {a f : Nat} {mode : CallMode} (step : ExtStep X σ (.atom a) (.atom f) vs mode)
    (hn : NoHandlers σ) {e : Exception} (raises : ∀ s : State World,
      BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run X.runtime X.code.exports X.code.funs s mode
        (unwrapApply X.runtime a f vs) = s.raise e) :
    ∃ trs, eraseInternalEvents trs = [] ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  obtain ⟨trs, her, h0⟩ := ext_unwrapped step
  refine ⟨trs, her, ?_⟩
  rw [h0, raises, raise_charged hn]; rfl

private theorem ext_raised_same {m₀ f₀ a f c : Nat} {xs : List FullVal} {evs : Trace} {mode : CallMode}
    (step : ExtStep X σ (.atom m₀) (.atom f₀) vs mode) (md : σ.currentModule = X.m)
    (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs c)
    (builtin : X.code.exports a f xs.length = .builtin) (hn : NoHandlers σ)
    {σt : MachEv.State World}
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm a f xs.length)
    (ahead : BeamcProofs.CertCheck.WorldAhead.Ahead X.runtime X.arch X.prog σ σt)
    (hmod : X.prog.modAtom σt.func = X.m) {ws : List (BitVec 64)}
    (same : ArgsRepr (heapView X.arch X.prog σt) ws xs) {e : Exception} {w₁ : World} {ev : Trace}
    (hst : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) a f xs = (.raised e, w₁, ev)) :
    ∃ trs, eraseInternalEvents trs = eraseInternalEvents ev ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  rcases step with h | ⟨m', f', hm, hf, h⟩
  · exact apply_raised_same h md unwraps builtin hn fa adm ahead hmod same hst
  · obtain ⟨-, msgs, apart, -⟩ := ahead
    rw [hmod, ← md] at hst
    have o := fa.builtin σ.currentModule a f _ adm apart
    have t := X.runtime.bifStep_trace_of_outcome o
    rw [hst] at o t
    cases hm; cases hf
    obtain ⟨c1, -, -, -⟩ := charge_keeps σ X.runtime 1
    rcases hb : X.runtime.bifStep σ.process.world σ.currentModule a f xs with ⟨o', w', tb'⟩
    have hcb : X.runtime.callBif (σ.charge X.runtime 1).2.process σ.currentModule a f xs =
        (.raised e, { (σ.charge X.runtime 1).2.process with world := w' }, tb') := by
      unfold Runtime.callBif
      rw [Runtime.bifCall_of_no_ctx (BeamcProofs.Sim.F0.argsRepr_no_ctx same), c1, hb]
      rw [hb] at o; simp only at o; rw [o]
    obtain ⟨trs, her, h0⟩ := ext_unwrapped (.inr ⟨m₀, f₀, rfl, rfl, h⟩)
    refine ⟨trs ++ tb', by simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, her, hb] at t ⊢; exact congrArg eraseInternalEvents t.symm, ?_⟩
    rw [h0, unwraps]
    simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, builtin,
      show (σ.charge X.runtime 1).2.currentModule = σ.currentModule from rfl, hcb]
    simp only [State.raise, State.charge, BeamcProofs.RouteB.Checker.CutUnwindEntry.unwind_noHandler _ _ hn.1 hn.2,
      TracedStep.prepend, List.append_assoc]

end ExtHelpers

/-- `resolver_call_at` (`prop_block = true`) and `resolver_handler_call_at` (`prop_block = false`)
are strictly mutually exclusive at any resolver position `cl.pos`. -/
theorem not_atHandlerResolver_of_resolver_call_at {g : Nat} {s : MachEv.State World}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hlp : LP (P.W g).mf (P.W g).p0.label_pos)
    (hbelow : LabelsBelow (P.W g).mf)
    (huniq : BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val)
    (ft : s.func = g) (hpc : s.m.pc = cl.pos.val)
    (hrC : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true) :
    ¬ AtHandlerResolver P s := by
  rintro ⟨-, q', hq', hrH⟩
  have hqE : q' = cl.pos := UScalar.eq_of_val_eq (by rw [hpc] at hq'; exact hq'.symm)
  subst hqE
  rw [ft] at hrH
  obtain ⟨-, l1, -, -, -, hjcc, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrH
  unfold mach_verify.segprod.resolver_call_at at hrC
  obtain ⟨i, hi, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  dsimp only at hrC
  split at hrC
  · have e := Result.ok_injective hrC; simp at e
  obtain ⟨i2, hi2, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨mo, hmo, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨⟨p1, cmp_ok⟩, hcmp, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨i3, hi3, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨mo1, hmo1, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨jcc_ok, hjcc_ok, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨mo2, hmo2, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  obtain ⟨call_ok, hcall_ok, hrC⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrC
  have hc : cmp_ok = true ∧ jcc_ok = true ∧ call_ok = true := by
    clear hcmp hjcc_ok hcall_ok hmo hmo1 hmo2 hi hi2 hi3
    revert hrC
    cases cmp_ok <;> cases jcc_ok <;> cases call_ok <;> simp
  obtain ⟨rfl, rfl, rfl⟩ := hc
  have hp1 : (P.W g).p0 = p1 := by
    cases mo <;> first
      | (simp at hcmp; done)
      | (rename_i a imm
         by_cases ha : a = (P.W g).p0.ri.cret
         · subst ha
           simp only [↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at hcmp
           exact hcmp.1
         · simp [ha] at hcmp)
  subst hp1
  have hmo1_eq : mo1 = .Jcc .Eq l1 := by
    have hget : (P.W g).mf.ops.val[cl.pos.val + 2]? = some mo1 :=
      BeamcProofs.RouteB.Checker.MacroWindow.op_at hi3 hmo1
    rw [hjcc] at hget
    exact Option.some.inj hget.symm
  rw [hmo1_eq] at hjcc_ok
  exact BeamcProofs.RouteB.Checker.RtOutResolver.not_prop_of_resolver_handler_call hrH hjcc hlp hbelow huniq hjcc_ok

/-- A `CallRt ApplyMfa` barrier with empty immediate list (`imm = []`) came from `apply_call`
(`resolver_call_at`), not `apply_handler_call` (which always emits `imm = [1#u64]`). -/
theorem one_op_applyMfa_imm_nil_resolver {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {ar ar' : XA} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32} {first first' prev prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {k op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa k) pos sp start onPath first prev sub =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', onPath', first', prev', sub'))
    (himm : imm.val = []) :
    mach_verify.segprod.resolver_call_at p' mf pos = ok true := by
  obtain ⟨⟨-, -, h1⟩ | ⟨-, hh, h1, -, -⟩ | ⟨hb, h1, -, -⟩, -, -, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa h
  · exact absurd rfl (BeamcProofs.CertCheck.SegprodTrace.apply_mfa_tail_nst h1 _ _)
  · exfalso
    unfold mach_verify.segprod.apply_handler_call at h1
    obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    obtain ⟨o, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    cases o with
    | none =>
      have e := (Prod.mk.inj (Result.ok_injective h1)).1
      cases e
    | some _ =>
      obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      split at h1
      · have e := (Prod.mk.inj (Result.ok_injective h1)).1
        cases e
      · obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        split at h1
        · obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          obtain ⟨⟨r0, _⟩, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          obtain ⟨cf, hcf, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          cases cf with
          | Break _ =>
            obtain ⟨r1, hr1, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            have e := (Prod.mk.inj (Result.ok_injective h1)).1
            cases r0 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            subst hcf
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
            subst hr1
            cases e
          | Continue _ =>
            obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            obtain ⟨⟨ws', _⟩, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            obtain ⟨⟨roots', _⟩, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            obtain ⟨v, hv, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
            have e := (Prod.mk.inj (Result.ok_injective h1)).1
            cases e
            unfold mach_verify.segprod.one at hv
            have hvv := BeamcProofs.Ssa.push_ok _ _ _ hv
            rw [hvv] at himm
            simp at himm
        · have e := (Prod.mk.inj (Result.ok_injective h1)).1
          cases e
  · rcases BeamcProofs.CertCheck.SegprodTrace.apply_mfa_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨_, _, _, e, hp⟩
    · cases e
    · cases e
      subst hp
      exact resolver_call_at_congr
        (p := { p with resolved := none, resolver_pos := pos }) (p' := p) ⟨rfl, rfl, rfl, rfl⟩ hb

/-- A `CallRt ApplyMfa` barrier with non-empty immediate list (`imm ≠ []`) came from `apply_handler_call`
(`resolver_handler_call_at`), not `apply_call` (which always emits `imm = []`). -/
theorem one_op_applyMfa_imm_ne_nil_handler {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {ar ar' : XA} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32} {first first' prev prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {k op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa k) pos sp start onPath first prev sub =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', onPath', first', prev', sub'))
    (himm : imm.val ≠ []) :
    mach_verify.segprod.resolver_handler_call_at p' mf pos = ok true := by
  obtain ⟨⟨-, -, h1⟩ | ⟨-, hh, h1, -, -⟩ | ⟨-, h1, -, -⟩, -, -, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa h
  · exact absurd rfl (BeamcProofs.CertCheck.SegprodTrace.apply_mfa_tail_nst h1 _ _)
  · rcases BeamcProofs.CertCheck.SegprodTrace.apply_handler_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨_, _, _, _, e, hp⟩
    · cases e
    · cases e
      subst hp
      exact resolver_handler_call_at_congr
        (p := { p with resolved := none, resolver_pos := pos }) (p' := p) ⟨rfl, rfl, rfl, rfl⟩ hh
  · rcases BeamcProofs.CertCheck.SegprodTrace.apply_mfa_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨_, _, _, e, -⟩
    · cases e
    · cases e
      exact absurd rfl himm

set_option maxHeartbeats 1000000 in
/-- **What a dynamic apply's call did where it is no tail call** (`StepFacts.out` there): the resolver ran a builtin,
the source past its row, or it raised, the source raising the same. `enter`: the case left, where the resolver's answer
is another function's entry. -/
theorem out_callApply (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) (entC : EntryCsr P abiReal eC ks (R.T.st k.1))
    (pend : Pend P R ks k.1) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (nT : ¬ TailRes (P.W g) cl)
    (nhH : ¬ mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true)
    (enter : ∀ j, k'.1 = j + 4 → Resolved P R.T.st j →
      R.T.st j = movePc (R.T.st k.1) cl.pos.val → (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret →
      (∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
        (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0) →
      RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
        (movePc (R.T.st k.1) cl.pos.val)) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
  -- the row
  obtain ⟨coll, next⟩ : (P.tbl.row (.rt .ApplyMfa)).collects = true ∧ (P.tbl.row (.rt .ApplyMfa)).resumes = .next := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl⟩
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyMfa) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  -- both sides at the call
  obtain ⟨vm, vf, vs, X⟩ := apply_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨op, imm, args, roots, ws, hr, h_imm, b, j, sb, dst, h_hb, h_pc, h_ty, h_free, h_nt, h_src, h_ins, h_hk⟩ :
      ∃ op imm args roots ws,
        cl.r = .Ok (.Step (.Barrier op imm args roots) ws) ∧
        imm.val = [] ∧
        ∃ b j sb dst,
          (P.X g).f.blocks.val[b]? = some sb ∧
          σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + j ∧
          (P.X g).f.val_types.val[dst.val]? = some .Term ∧
          σ1.frame.caught = none ∧
          ¬ AtTail (P.X g) σ1 ∧
          ExtStep (P.X g) σ1 vm vf vs (.keep (slot (P.X g).entry dst)) ∧
          (∃ ins, sb.instrs.val[j]? = some ins ∧
            BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [dst] ∧
            (∀ d a x, ins ≠ .Prim d .GetException a x) ∧
            (∀ d a x, ins ≠ .Prim d .MapGetElements a x)) ∧
          (∀ {tr0 : Trace} {s' : MachEv.State World},
            AtResolver P (movePc (R.T.st k.1) cl.pos.val) →
            ¬ AtHandlerResolver P (movePc (R.T.st k.1) cl.pos.val) →
            RaiseLand.StackLand P.code σ1 →
            P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
              some (.rt .ApplyMfa) →
            MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyMfa))
              (movePc (R.T.st k.1) cl.pos.val) tr0 s' →
            s'.m.regs P.arch.retReg = 0 →
            ResolverSite P abiReal (movePc (R.T.st k.1) cl.pos.val) σ1) := by
    have pos := pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    rcases X.src.resolve_left (fun h => nT h.1) with
      ⟨⟨op, imm, args, roots, ws, hr, himm⟩, b, j, sb, dst, m, fn, us, cRow⟩ |
      ⟨⟨op, imm, args, roots, ws, hr, himm⟩, b, j, sb, dst, m, fn, bargs, hvm, hvf, bRow⟩ |
      ⟨⟨op, imm, args, roots, ws, hr, himm_ne⟩, -, -, -, -, -, -, -, -, _⟩
    · have free : σ1.frame.caught = none := by
        obtain ⟨rq, qq, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at cRow.code cRow.hb cRow.hk
        have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
          rw [← e5, X.md, cRow.pc]; exact h1
        have erq : rq = .control (.callApply (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m)
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
            (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
          simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2.symm
        rw [erq] at at_
        refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h <;>
          first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)
      exact ⟨op, imm, args, roots, ws, hr, himm, b, j, sb, dst, cRow.hb, cRow.pc, cRow.ty, free,
        not_atTail cRow.hb cRow.hk cRow.pc, .inl (callApplyRow_step cRow X.md),
        ⟨_, cRow.hk, rfl, by nofun, by nofun⟩,
        fun atR nh hn hcalS sat hz => apply_raised_site S hg BL K AL A.call hcop
          (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
          (callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h))
          atR nh X (callApplyRow_step cRow X.md) hn hcalS sat hz⟩
    · have free : σ1.frame.caught = none := by
        obtain ⟨rq, qq, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at bRow.code bRow.hb bRow.hk
        have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
          rw [← e5, X.md, bRow.pc]; exact h1
        have erq : rq = .control (.callImport m.val fn.val
            (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
          simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2.symm
        rw [erq] at at_
        refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h <;>
          first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)
      have srcE : ExtStep (P.X g) σ1 vm vf vs (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst)) :=
        .inr ⟨m.val, fn.val, hvm, hvf, callBifApplyRow_step bRow X.md⟩
      refine ⟨op, imm, args, roots, ws, hr, himm, b, j, sb, dst, bRow.hb, bRow.pc, bRow.ty, free,
        not_atTail bRow.hb bRow.hk bRow.pc, srcE,
        ⟨_, bRow.hk, rfl, by nofun, by nofun⟩,
        fun atR nh hn hcalS sat hz => ?_⟩
      obtain ⟨w₁, hh⟩ := terms_holds K sat
      refine ⟨atR, nh, ?_, RetSiteOf.not_stepAt_resolver (by rw [ft]; exact F.table) S.uniq atR, fun cal h => ?_⟩
      · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.code g hg _ _ cl A.call n hcop (fun hrH =>
          nh ⟨⟨_, hcalS, by simp [ResolverCallee]⟩, cl.pos, rfl, by rw [ft]; exact hrH⟩)
        exact ⟨ops, pcs, ⟨h1, by rw [ft]; exact h2, by rw [ft]; exact h3, by rw [show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl]; exact h4,
          stack.1.2, callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h)⟩, h5,
          by rw [show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl]; exact h6⟩
      obtain rfl : cal = .rt .ApplyMfa := Option.some.inj (h.symm.trans hcalS)
      have zero := fun (m₀ f₀ : Nat) (ea : vm = .atom m₀) (ef : vf = .atom f₀) =>
        terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small X.args BL.xret0 AL.nonzero AL.code0 hz
      have eU : ∀ m' f', unwrapApply (P.X g).runtime m' f' vs = unwrapApplyBy P.prog.isApply m' f' vs := fun m' f' => by
        rw [e4]; exact AL.unwraps m' f' vs
      have shown := fun (m₀ f₀ : Nat) => unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
      refine rowRaises_terms K.terms X.mod X.func X.arity X.small X.args (fun bad => ?_) ?_ ?_ ?_ ?_
      · obtain ⟨trs, pr, t1, pk', t2⟩ := ext_badarg srcE hn.frame bad
        rw [e4, e5] at t2
        exact ⟨trs, _, t1, t2⟩
      · rintro m₀ f₀ ea ef a f xs evs c hu adm outcome w₂ tr' hst
        obtain ⟨e, hstep⟩ := (zero m₀ f₀ ea ef).1 _ _ _ _ _ hu adm
        have same3 := hstep.symm.trans hst
        have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
        have hev := congrArg (fun q => q.2.2) same3
        have sh := shown m₀ f₀; rw [hu] at sh
        obtain ⟨argWord, same⟩ := words_of_shown sh
        obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
          own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl same
        obtain ⟨-, msgs, apart, -⟩ := ahX
        have hstX := hstep
        rw [← e4, hmod] at hstX
        have o := flX.1.builtin σ1.currentModule a f _ flX.2 apart
        have trX := (P.X g).runtime.bifStep_trace_of_outcome o
        rw [hstX] at o trX
        have src0 : ExtStep (P.X g) σ1 (.atom m₀) (.atom f₀) vs (.keep (slot (P.X g).entry dst)) := by
          rw [← ea, ← ef]; exact srcE
        obtain ⟨trs, pr, t1, t2, -⟩ := ext_raised_from src0 hn.frame ((eU _ _).trans hu) buX
          (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) o.symm
        rw [e4, e5] at t2
        exact ⟨e, trs, _, ho.symm, (t1.trans (congrArg eraseInternalEvents trX.symm)).trans (by exact congrArg (fun q => eraseInternalEvents q.2.2) same3), t2⟩
      · rintro m₀ f₀ ea ef a f xs evs c hu adm
        obtain ⟨none, notFirst⟩ := (zero m₀ f₀ ea ef).2.1 _ _ _ _ _ hu adm
        have src0 : ExtStep (P.X g) σ1 (.atom m₀) (.atom f₀) vs (.keep (slot (P.X g).entry dst)) := by
          rw [← ea, ← ef]; exact srcE
        obtain ⟨trs, pr, t1, -, t2⟩ := ext_ends_from src0 hn.frame (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
          rw [eU, hu]; exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s (.keep _)
        rw [e4, e5] at t2
        exact ⟨none, trs, _, t1, t2⟩
      · rintro m₀ f₀ ea ef fv m' index n' caps xs evs c hu
        have ne : n' ≠ xs.length := by
          intro hn'
          have big := (zero m₀ f₀ ea ef).2.2 _ _ _ _ _ _ _ _ hu hn'
          have sh := shown m₀ f₀; rw [hu] at sh
          obtain ⟨e, sh, -⟩ := sh; rw [e] at sh
          obtain ⟨code, hlam⟩ := lambda_of_shown sh
          have few := (AL.lambda _ _ _ _ _ hlam).1
          have e256 : abiReal.xMax = 256 := by simp [abiReal]
          omega
        have src0 : ExtStep (P.X g) σ1 (.atom m₀) (.atom f₀) vs (.keep (slot (P.X g).entry dst)) := by
          rw [← ea, ← ef]; exact srcE
        obtain ⟨trs, pr, t1, -, t2⟩ := ext_ends_from src0 hn.frame
          (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
          rw [eU, hu]; exact run_badarity ne s (.keep _)
        rw [e4, e5] at t2
        exact ⟨ne, trs, _, t1, t2⟩
      · rintro m₀ f₀ ea ef e evs c hu
        have src0 : ExtStep (P.X g) σ1 (.atom m₀) (.atom f₀) vs (.keep (slot (P.X g).entry dst)) := by
          rw [← ea, ← ef]; exact srcE
        obtain ⟨trs, pr, t1, -, t2⟩ := ext_ends_from src0 hn.frame (e := e) fun s => by
          rw [eU, hu]; rfl
        rw [e4, e5] at t2
        exact ⟨trs, _, t1, t2⟩
    · exfalso
      obtain ⟨hs, -⟩ := A.bar
      have ok' := (F.table.inv ci hs).ok _ _ A.call
      have eqc := cl.eq
      rw [hr] at eqc
      exact nhH (resolver_handler_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest)
        (one_op_applyMfa_imm_ne_nil_handler (by rw [← hcop]; exact eqc) himm_ne))
  have hereS := X.here
  have md := X.md
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -, -, -, -, -, -⟩ := apply_pair R0 S hg G H hcop al8 hnc
  have free : σ1.frame.caught = none := h_free
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0
  · -- the call raised
    obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
    rw [hsi] at atR
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.rt .ApplyMfa) := by
      rw [ft]
      exact hcal
    have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
    rw [hsi] at sat
    have sat0 := sat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat0
    rw [K.terms] at hh
    have hn : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
    have src := h_src
    have eU : ∀ m f, unwrapApply (P.X g).runtime m f vs = unwrapApplyBy P.prog.isApply m f vs := fun m f => by
      rw [e4]
      exact AL.unwraps m f vs
    have shown := fun (m₀ f₀ : Nat) => unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
    have zero := fun (m₀ f₀ : Nat) (ea : vm = .atom m₀) (ef : vf = .atom f₀) =>
      terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small X.args BL.xret0 AL.nonzero AL.code0 hz
    obtain ⟨hs, -⟩ := A.bar
    have ok' := (F.table.inv ci hs).ok _ _ A.call
    have eqc := cl.eq
    rw [hr] at eqc
    obtain ⟨-, -, hrA⟩ := barrier_of_resOp ho eqc
    have hres_ops : ∃ l n1,
        (P.W g).mf.ops.val[cl.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret 0#i32) ∧
        (P.W g).mf.ops.val[cl.pos.val + 2]? = some (.Jcc .Eq l) ∧
        (P.W g).mf.ops.val[cl.pos.val + 3]? = some (.CallInd (P.W g).p0.ri.cret n1) := by
      rcases hrA with h | h
      · exact MacroWindow.resolver_ops (resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) h)
      · exact MacroWindow.resolver_handler_ops (resolver_handler_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) h)
    obtain ⟨l, n1, o1, o2, o3⟩ := hres_ops
    have up1 : dep g (cl.pos.val + 1) = true := by
      have u3 := cs.run.depth.callInd _ _ _ _ ((opP _).trans o3)
      have u2 := (cs.run.depth.next _ _ _ ((opP _).trans o2) (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans u3
      exact (cs.run.depth.next _ _ _ ((opP _).trans o1) (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans u2
    have hres_call : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
      resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest)
        (one_op_applyMfa_imm_nil_resolver (by rw [← hcop]; exact eqc) h_imm)
    have nhR : ¬ AtHandlerResolver P (movePc (R.T.st k.1) cl.pos.val) :=
      not_atHandlerResolver_of_resolver_call_at (by rw [← ok'.pb.2.labelPos]; exact ok'.pb.1)
        F.table.below F.table.uniq ft rfl hres_call
    refine .resolver (h_hk atR nhR hn hcalS sat hz)
      fun q hq hkq => ?_
    obtain ⟨trs, pr, e, tn, rz, eff⟩ : ∃ (trs : Trace) (pr : Process World) (e : Exception), e.stacktrace = .nil ∧
        RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } ∧
        ∀ {tr : Trace} {s1 : MachEv.State World} (w₂ : World),
          MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
            (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
          EffectAhead P.runtime P.prog.f0Adm (R.T.st k.1).proc.pid σs
            { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂ := by
      by_cases atoms : ∃ a f, vm = .atom a ∧ vf = .atom f
      · obtain ⟨m₀, f₀, rfl, rfl⟩ := atoms
        cases hu : unwrapApplyBy P.prog.isApply m₀ f₀ vs with
        | call a f xs evs c =>
          by_cases adm : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
          · have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
            rw [hu] at u0
            obtain ⟨-, -, u0⟩ := u0
            rw [ite_eq_left (Or.inl adm)] at u0
            obtain ⟨outcome, -, hstep, ans⟩ := u0
            obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
              cases outcome with
              | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
              | raised e => exact ⟨e, rfl, ans.2.2.2⟩
            have sh := shown m₀ f₀
            rw [hu] at sh
            obtain ⟨argWord, sameW⟩ := words_of_shown sh
            obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
              own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl sameW
            obtain ⟨-, msgs, apart, -⟩ := ahX
            have hstX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world σ1.currentModule a f xs =
                (.raised e, w₁, R.T.ev i) := by
              rw [e4, ← hmod]
              exact hstep
            obtain ⟨trs, pr, -, rz, hpr⟩ := ext_raised_from src hn.1 ((eU _ _).trans hu) buX
              (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) (by
                have o := flX.1.builtin σ1.currentModule a f _ flX.2 apart
                rw [hstX] at o
                exact o.symm)
            have called : Called (P.X g).runtime σ1 { σ1 with process := pr } a f xs := by
              obtain ⟨-, cm, cp, -⟩ := charge_keeps σ1 P.runtime 1
              rw [hpr, e4]
              exact ⟨rfl, cm, cp⟩
            rw [e4] at called
            rw [e4, e5] at rz
            exact ⟨trs, pr, e, htn, rz, fun w₂ h => by
              have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
              rw [hu] at u
              obtain ⟨-, -, u⟩ := u
              rw [ite_eq_left (Or.inl adm)] at u
              obtain ⟨o2, -, hs2, -⟩ := u
              exact effect_of_call pk called ⟨xs, o2, rfl, Or.inl adm, sameW, hs2⟩ adm hmod sameW⟩
          · obtain ⟨none, notFirst⟩ := (zero m₀ f₀ rfl rfl).2.1 _ _ _ _ _ hu adm
            obtain ⟨trs, pr, -, keep, rz⟩ := ext_ends_from src hn.1 (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
              rw [eU, hu]
              exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s (.keep _)
            rw [e4, e5] at rz
            exact ⟨trs, pr, ⟨.error, .atom atomUndef, .nil⟩, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
              have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
              rw [hu] at u
              obtain ⟨byName, -, u⟩ := u
              rw [ite_eq_right fun h' => adm (h'.elim id byName), none] at u
              exact u.2.1)⟩
        | localFun fv m index n caps xs evs c =>
          have ne : n ≠ xs.length := by
            intro hn'
            have big := (zero m₀ f₀ rfl rfl).2.2 _ _ _ _ _ _ _ _ hu hn'
            have sh := shown m₀ f₀
            rw [hu] at sh
            obtain ⟨e, sh, -⟩ := sh
            rw [e] at sh
            obtain ⟨code, hlam⟩ := lambda_of_shown sh
            have few := (AL.lambda _ _ _ _ _ hlam).1
            have e256 : abiReal.xMax = 256 := by simp [abiReal]
            omega
          obtain ⟨trs, pr, -, keep, rz⟩ := ext_ends_from src hn.1
            (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
              rw [eU, hu]
              exact run_badarity ne s (.keep _)
          rw [e4, e5] at rz
          exact ⟨trs, pr, _, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
            have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
            rw [hu] at u
            have u : MachEv.resolveLocal P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) _ w₂ _ fv m index n caps xs := u
            unfold MachEv.resolveLocal at u
            rw [ite_eq_right ne] at u
            exact u.2.1)⟩
        | raise e evs c =>
          obtain ⟨trs, pr, -, keep, rz⟩ := ext_ends_from src hn.1 (e := e) fun s => by
            rw [eU, hu]
            rfl
          rw [e4, e5] at rz
          exact ⟨trs, pr, e, unwrapApplyBy_raise_nil _ _ _ _ hu, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
            have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
            rw [hu] at u
            exact u.2.1)⟩
      · have no : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f) := fun a f h => atoms ⟨a, f, h⟩
        obtain ⟨trs, pr, -, keep, rz⟩ := ext_badarg src hn.1 no
        rw [e4, e5] at rz
        exact ⟨trs, pr, badarg, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
          simp only [MachEv.RowSem.holds] at h
          obtain ⟨vm', vf', rm', rf', h⟩ := h
          obtain rfl : vm = vm' := FullRepr.functional X.mod rm'
          obtain rfl : vf = vf' := FullRepr.functional X.func rf'
          split at h
          · exact absurd ⟨rfl, rfl⟩ (no _ _)
          · exact h.2.1)⟩
    have hin1 : InLen R.T.len (q + 1) := hkq ▸ hin'
    have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hq]; exact hcalS) (R.T.step q hin1)).2
    rw [hq] at satq
    have cbq := CallContract.rowSat_callBack satq next hereS.extra
    have hereq : RunHere P dep (R.T.st (q + 1)) := here _ hin1 cbq.running
    have fq : (R.T.st (q + 1)).func = g := cbq.func.trans fk
    have pq : (R.T.st (q + 1)).m.pc = cl.pos.val + 1 := cbq.pc
    have upq : dep (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc = true := by
      rw [fq, pq]
      exact up1
    have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
        Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
        Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
      have fc := S.ret.fc
      have sat' := satq
      rw [x86] at fc sa ka sat' ⊢
      exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc hereS.frames hereS.probe
        hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [K.terms]; rfl) sat' sa ka
    have stackq : StackR P abiReal R row ks { σ1 with process := pr } (R.T.st (q + 1)) :=
      stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) satq
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
        fun w₂ h => eff w₂ (by rw [K.terms] at h; exact h)
    have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 entC
    have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
      rw [hkq]
      exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
    have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
    rw [hkq] at pendq
    exact unwStacked_here S x86 cs hereq (.inl upq) rz tn (by rw [← e4, ← e5]; exact X.safe) stackq entq pendq
  have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
  by_cases entered : ∃ j, k'.1 = j + 4 ∧ Resolved P R.T.st j ∧ R.T.st j = movePc (R.T.st k.1) cl.pos.val ∧
      (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret
  · obtain ⟨j, h1, h2, h3, h4⟩ := entered
    exact enter j h1 h2 h3 h4 ret
  -- the resolver ran a builtin
  obtain ⟨j1, V⟩ := went S r x86 hg here hlt hin' hB nB br stack.1.1 A ho ret fun j h1 h2 h3 _ =>
    Classical.byContradiction fun h4 => entered ⟨j, h1, h2, h3, h4⟩
  obtain ⟨-, k4, hw, hfE, hpcE, _, _, hind⟩ := V.shape.resolve_left fun h => nT h.1
  have isXret : (R.T.st (j1 + 1)).m.regs P.arch.retReg = P.prog.xret :=
    Classical.byContradiction fun h => entered ⟨j1, k4, V.res, V.here, h⟩
  have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by omega)
  have hev : ev = R.T.ev j1 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · exact absurd he (Nat.ne_of_lt h)
    · rw [h]
      exact evs_at R.T V.lo (by omega) hin' (fun m a b => (V.pass m a b).call) fun m a b => (V.mid m a b).quiet
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [V.here, ft]; exact hcal)
    (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  obtain ⟨w₁, hh⟩ := terms_holds K sat
  have ran : ∀ {w₂}, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
      (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) → ∃ m₀ f₀ a f xs evs c, vm = .atom m₀ ∧
        vf = .atom f₀ ∧ unwrapApply P.runtime m₀ f₀ vs = .call a f xs evs c ∧
        F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length ∧ ∃ argWord v,
          BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st (j1 + 1)) (R.T.ev j1) w₂
            argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs.length xs v := by
    intro w₂ h
    obtain ⟨m₀, f₀, ea, ef, ans⟩ := X.answer AL h V.res.2
    rcases ans with ⟨a, f, xs, evs, c, hu, adm, -, argWord, v, back⟩ | ⟨-, -, _, _, Q⟩
    · exact ⟨m₀, f₀, a, f, xs, evs, c, ea, ef, hu, adm, argWord, v, back⟩
    · -- no function's x-entry is `beamc_xret`
      have at_ := Q.entry
      rw [isXret, S.xret] at at_
      cases at_
  obtain ⟨m₀, f₀, a, f, xs', evs, c', rfl, rfl, hu, adm, argWord, v, back0⟩ := ran hh
  have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
    rw [x86]
    exact PP.view
  have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) v := by
    rw [view]
    exact back0.word
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    refine noFail_ind F.table hfE hpcE hind (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) ?_
    rw [e0, hw]
    exact hv
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have up : dep g cl.pos.val = true :=
    cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.callInd _ _ _ _ ((opP _).trans hind)))
  have CL := cutLabels_of (S.facts g hg) F.entry
  -- the machine's half
  obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
    arm stack A he ra hereS hcal next coll ⟨by nofun, by nofun⟩ (.inr ⟨_, hcop⟩) named up V nf ⟨v, hv⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => by
      obtain ⟨a, op0, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
        apply_pair R0 S hg G H hcop al8 hnc
      have hne : op0 ≠ certcheck_mach.path_check.B_PRIM := by
        obtain ⟨first, -⟩ := bar_at H
        obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk, -⟩ :=
          applyMfa_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
        have hkind := BS.kind.symm.trans hk
        have hop_eq : op0 = op1 := (opt_verify.seg.StepKind.Barrier.inj hkind).1
        rw [hop_eq]
        rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide
        · unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide
      exact ⟨a, op0, immB, xs, ro, ha, BS, hne, resTy⟩)
    fun ci hs y y' a tpc sT spR ctxR => by
      refine ⟨tgtPc_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg
        (by rw [x86]; exact BeamcProofs.Sim.F0.archOk_x86) (by rw [x86]; decide) S.ret.rh
        (len := k'.1) ⟨S.thunk, S.xret, fun i h rs pk nt => r.xret i (hin'.le h) rs pk (.inl nt)⟩ CL hlt (Nat.le_refl _) hin' hB nB
        br hs tpc sT (F.fwd ci hs) spR ctxR ho hr ret (fun i hi _ _ _ => by
          obtain rfl : i = j1 := by omega
          exact isXret), ?_⟩
      rw [seen_step F.table hs (F.fwd ci hs) sT ho hr]
      exact reads_asBack hw
  -- the source's half
  obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
    own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl back0.repr
  have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
      argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v := ⟨back0.len, back0.adm, back0.repr, back0.step, hv⟩
  have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
      (R.T.ev j1) w₁ argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v := by
    rw [eA, eP, e4]
    exact back
  obtain ⟨tr', σ', hs1, land1, called, lane, er1, st1, hd1⟩ :
      ∃ tr' σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr' σ' ∧
        (∃ ins, sb.instrs.val[j]? = some ins ∧
          BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [dst] ∧
          SrcRet (P.X g).runtime (P.X g).code (P.X g).entry ins σ1 σ') ∧
        Called (P.X g).runtime σ1 σ' a f xs' ∧
        σ'.frame.regs (slot (P.X g).entry dst) = some v ∧
        eraseInternalEvents tr' = eraseInternalEvents (R.T.ev j1) ∧
        σ'.stack = σ1.stack ∧ σ'.frame.handlers = σ1.frame.handlers := by
    obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
    obtain ⟨-, _, apart, -⟩ := ahX
    obtain ⟨-, ansX⟩ := backX.answer flX.1 flX.2 apart (modX.trans X.md.symm) sameX
    obtain ⟨trs, her, h0⟩ := ext_unwrapped h_src
    have huX := hu; rw [← e4] at huX
    rcases hb : (P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs' with ⟨o, w, tb⟩
    rw [hb] at ansX; simp only at ansX; subst ansX
    have tans : R.T.ev j1 = tb := by
      have o0 := flX.1.builtin ((P.X g).prog.modAtom (movePc (R.T.st k.1) ↑cl.pos).func) a f xs'
        (by rw [backX.len]; exact flX.2) apart
      have t0 := (P.X g).runtime.bifStep_trace_of_outcome o0
      rw [backX.step, modX.trans X.md.symm, hb] at t0
      exact t0
    have hcb : (P.X g).runtime.callBif (σ1.charge (P.X g).runtime 1).2.process σ1.currentModule a f xs' =
        (.returned v, { (σ1.charge (P.X g).runtime 1).2.process with world := w }, tb) := by
      unfold Runtime.callBif; rw [Runtime.bifCall_of_no_ctx (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX), c1, hb]
    have hs : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
        .next (trs ++ tb)
          (({ σ1 with process := { (σ1.charge (P.X g).runtime 1).2.process with world := w } } : State World).advance.withRegs
            (σ1.frame.regs.write (slot (P.X g).entry dst) v)) := by
      rw [h0, huX]
      simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, buX,
        show (σ1.charge (P.X g).runtime 1).2.currentModule = σ1.currentModule from rfl, hcb]
      show TracedStep.prepend trs (TracedStep.prepend tb (.next [] _)) = _
      simp [TracedStep.prepend, returnCall, State.charge]
    obtain ⟨ins, hins, hone, hne, hnm⟩ := h_ins
    refine ⟨trs ++ tb, _, hs, ⟨ins, hins, hone, ?_⟩, ⟨by rw [hb]; rfl, c2, c3⟩, ?_, ?_, rfl, rfl⟩
    · refine {
        md := rfl
        pc := rfl
        none' := fun h => by rw [hone] at h; cases h
        val := fun d hd => by
          rw [hone] at hd
          obtain rfl : dst = d := by simpa using hd
          exact ⟨v, by simp [State.withRegs, RegFile.write]⟩
        safe := BeamcProofs.SsaSym.Ext.safeFrom_next X.safe (BeamcProofs.Top.resumeStep_next hs)
        one := hne
        noMap := hnm
      }
    · simp [State.withRegs, RegFile.write]
    · simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, her, tans]
  obtain ⟨ins1, hins1, hone1, land_ret⟩ := land1
  rw [e4] at called
  have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ' := by
    refine Or.inl ⟨h_nt, ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩, ?_⟩
    have eqC : σ'.frame.caught = σ1.frame.caught := by
      obtain ⟨-, _, apart, -⟩ := ahX
      obtain ⟨-, ansX⟩ := backX.answer flX.1 flX.2 apart (modX.trans X.md.symm) sameX
      have hs' := hs1
      obtain ⟨trs, -, h0⟩ := ext_unwrapped h_src
      have huX := hu; rw [← e4] at huX
      rw [h0, huX] at hs'
      obtain ⟨c1, -, -, -⟩ := charge_keeps σ1 (P.X g).runtime 1
      rcases hb : (P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs' with ⟨o, w, tb⟩
      rw [hb] at ansX; simp only at ansX; subst ansX
      simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, buX, Runtime.callBif,
        Runtime.bifCall_of_no_ctx (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX),
        show (σ1.charge (P.X g).runtime 1).2.currentModule = σ1.currentModule from rfl, c1, hb,
        returnCall, TracedStep.prepend] at hs'
      rw [← (TracedStep.next.inj hs').2]
      rfl
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) sat PP own1
      stack pk st1 (fun h => hd1.trans h) free (.of_eq eqC) fun w₂ h => ?_
    rw [K.terms] at h
    obtain ⟨_, _, _, _, _, _, _, ea, ef, hu', -, _, v', b'⟩ := ran h
    cases ea
    cases ef
    cases hu.symm.trans hu'
    exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ adm hmod b'.repr
  exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
    S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun) run stop hQ
    (fun R' st2 res held hreg => .inl ⟨.inl (callBack_row h_hb h_pc hins1 hone1 h_ty held land_ret
      ⟨v, lane, by rw [eA, eP]; exact hv⟩ (fun d a t => land_ret.noMap d a (some t))), hreg⟩) tgt) ent

end BeamcProofs.RouteB.Checker.RtOutCallApply
