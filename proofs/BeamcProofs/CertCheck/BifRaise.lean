import BeamcProofs.CertCheck.CallReturned
import BeamcProofs.CertCheck.CaughtPos

/-!
# A builtin call with an exception edge, on both sides (U1; P2)

`BifReturn` for a `CallBif` row that has an exception edge `t`. The source makes the machine's request, so it gets the
same answer:

* the builtin came back with a value (`BifBack`): the source lands at the next row (`callBif_both_edge`);
* it raised (`BifThrew`; the return register holds `THE_NON_VALUE`): the source lands at the edge's block
  (`callBif_both_threw`: `RaisedStep`), and that is the raised half of `CallEnd` (`callRaised_callBif`).

Both keep the caller's stack, and a frame without a handler stays without one (`callBif_edge_handlers`). What the frame holds of an exception
is as it was, or the call's own at the landing it went to (`CaughtPos.Gains`).

Premises as in `BifReturn` (`same`, `builtin`, `notApply`), and the edge's block with no parameter (`ht`, `nop`:
`handler_ok`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BifReturn

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Prog RowSem heapView ArgsRepr theNonValue)
open BeamcProofs.CertCheck.SrcBif (Called)
open BeamcProofs.CertCheck.CaughtPos (Gains LandPos landPos_of_target)
open BeamcProofs.CertCheck.WorldAhead (argsRepr_functional Ahead)
open BeamcProofs.CertCheck.CutWalk (CutCtx SrcRet RaisedStep CallRaised)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym.Ext (RowsAt safeFrom_next callBif_edge_returns callBif_edge_raises callBif_edge_row jump_ok)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand blockPc)

variable {World : Type}

/-! ## The machine's side -/

/-- **A row's builtin call raised `e`**: the call it made, with the values of the words `argWord`. -/
structure BifThrew (arch : Arch) (prog : Prog) (runtime : Runtime World) (s : MachEv.State World) (tr : Trace)
    (w₁ : World) (argWord : Nat → BitVec 64) (modAtom funAtom arity : Nat) (args : List FullVal)
    (e : Exception) : Prop where
  len : args.length = arity
  adm : F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity
  repr : ArgsRepr (heapView arch prog s) ((List.range arity).map argWord) args
  step : runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom args = (.raised e, w₁, tr)

/-- **The source's call raises too**: the same request, from a world some messages behind, with the same events. -/
theorem BifThrew.answer {arch : Arch} {prog : Prog} {runtime : Runtime World} {s : MachEv.State World}
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {modAtom funAtom arity : Nat} {args vs : List FullVal}
    {e : Exception} (b : BifThrew arch prog runtime s tr w₁ argWord modAtom funAtom arity args e)
    {admitted : Nat → Nat → Nat → Prop} {pid : EntityId} (fa : runtime.FetchApart pid admitted)
    (adm : admitted modAtom funAtom arity) {σ : State World} {msgs : List (Bool × FullVal)}
    (behind : runtime.Apart pid admitted σ.process.world msgs s.proc.world)
    (hmod : prog.modAtom s.func = σ.currentModule)
    (same : ArgsRepr (heapView arch prog s) ((List.range arity).map argWord) vs) :
    (runtime.bifStep σ.process.world σ.currentModule modAtom funAtom vs).1 = .raised e ∧
      (runtime.bifStep σ.process.world σ.currentModule modAtom funAtom vs).2.2 = tr := by
  obtain rfl := argsRepr_functional b.repr same
  have st := b.step
  have h := fa.builtin (prog.modAtom s.func) modAtom funAtom args (by rw [b.len]; exact adm) behind
  rw [st] at h
  rw [hmod] at h st
  refine ⟨h.symm, ?_⟩
  rw [← runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := s.proc.world) (by rw [st]; exact h), st]

/-! ## The source's side -/

/-- `Runtime.callBif` from its outcome; no argument is a match context. -/
theorem callBif_of_outcome {runtime : Runtime World} {process : Process World} {callerMod modAtom funAtom : Nat}
    {args : List FullVal} {o : BifOutcome} (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (h : (runtime.bifStep process.world callerMod modAtom funAtom args).1 = o) :
    runtime.callBif process callerMod modAtom funAtom args =
      (o, { process with world := (runtime.bifStep process.world callerMod modAtom funAtom args).2.1 },
        (runtime.bifStep process.world callerMod modAtom funAtom args).2.2) := by
  subst h
  unfold Runtime.callBif
  rw [Runtime.bifCall_of_no_ctx plain]

section
variable {X : CutCtx World} {b k : Nat} {sb tb : BeamcCore.Opt.ssa.SsaBlock}

/-- A protected call leaves no handler in the frame. -/
theorem finishCaughtCall_handlers {s s' : State World} {hd : Handler} {r : TracedStep (State World)} {tr : Trace}
    (h : finishCaughtCall s hd r = .next tr s') : s'.frame.handlers = [] := by
  cases r with
  | next ev next =>
    simp only [finishCaughtCall, TracedStep.next.injEq] at h
    rw [← h.2]
  | done _ _ => simp [finishCaughtCall] at h
  | blocked _ _ => simp [finishCaughtCall] at h
  | stuck => simp [finishCaughtCall] at h

/-- **After a `CallBif` with an exception edge a frame without a handler has none**, whatever the call did. -/
theorem callBif_edge_handlers {σ σ' : State World} {tr : Trace}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args (some t)))
    (ht : X.f.blocks.val[t.val]? = some tb) (nop : tb.params.val = []) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (h : FullSsa.step X.runtime X.code σ = .next tr σ') (clear : σ.frame.handlers = []) :
    σ'.frame.handlers = [] := by
  rcases callBif_edge_row X.runtime rows hb hk ht nop ⟨md, pc⟩ with e | ⟨edge, -, e⟩
  · rw [e] at h
    rcases hcb : X.runtime.callBif σ.process σ.currentModule m.val fn.val vs with ⟨o, pr, trb⟩
    cases o with
    | returned v =>
      have ex : exec X.runtime X.code σ (.prim ⟨.callBif m.val fn.val, args.val.map (operand X.entry),
          [slot X.entry dst], some (blockPc X.f X.base t.val)⟩) =
          .next trb ({ σ with process := pr }.advance.withRegs (σ.frame.regs.write (slot X.entry dst) v)) := by
        simp [FullSsa.exec, FullSsa.execPrim, reads, Prim.eval, hcb, FullSsa.bindResults]
      rw [ex] at h
      injection h with _ h
      rw [← h]
      exact clear
    | raised exc =>
      have ex : exec X.runtime X.code σ (.prim ⟨.callBif m.val fn.val, args.val.map (operand X.entry),
          [slot X.entry dst], some (blockPc X.f X.base t.val)⟩) =
          (jump X.runtime { σ with process := pr } (blockPc X.f X.base t.val)).prepend trb := by
        simp [FullSsa.exec, FullSsa.execPrim, reads, Prim.eval, hcb]
      obtain ⟨tr1, s1, hj, -, -, -, -, pk⟩ := jump_ok X.runtime { σ with process := pr } (blockPc X.f X.base t.val)
      rw [ex, hj] at h
      have h : (TracedStep.next (trb ++ tr1) s1 : TracedStep (State World)) = .next tr σ' := h
      injection h with _ h
      rw [← h]
      exact pk.handlers clear
  · rw [e] at h
    unfold execExt at h
    try dsimp only at h
    split at h
    · cases h
    · exact finishCaughtCall_handlers h

/-- **A paired `CallBif` with an exception edge that returned**: `callBif_both` for such a row. -/
theorem callBif_both_edge {σ : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args (some t)))
    (ht : X.f.blocks.val[t.val]? = some tb) (nop : tb.params.val = []) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm m.val fn.val arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args (some t)) σ σ' ∧
      Called X.runtime σ σ' m.val fn.val vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      (σ.frame.handlers = [] → σ'.frame.handlers = []) ∧ σ'.frame.caught = σ.frame.caught := by
  obtain ⟨-, pending, f, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fa adm f (hmod.trans md.symm) same
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have evs : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world)
      (by rw [st, ans]), st]
  obtain ⟨tr', σ', hs, er, hpc, hregs, hmd, hw, hmb, hpid, hst, hct⟩ :=
    callBif_edge_returns X.runtime rows hb hk ht nop ⟨md, pc⟩ safe reads notApply builtin
      (callBif_of_outcome (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans)
  refine ⟨tr', σ', hs, ⟨hmd, hpc, fun h => ?_, fun d hd => ?_, ?_, (by intros; simp), (by intros; simp)⟩, ⟨hw, hmb, hpid⟩, ⟨v, ?_, back.word⟩,
    by rw [er, evs], hst, callBif_edge_handlers rows hb md pc hk ht nop reads hs, hct⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, hregs⟩
  · exact safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · rw [hregs]
    simp [RegFile.write]

/-- **A paired `CallBif` that came back with a value**, with an exception edge or without. -/
theorem callBif_both_any {σ : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
    (edge : ∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t →
      ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [])
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args fail)) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm m.val fn.val arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args fail) σ σ' ∧
      Called X.runtime σ σ' m.val fn.val vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      (σ.frame.handlers = [] → σ'.frame.handlers = []) ∧ σ'.frame.caught = σ.frame.caught := by
  cases fail with
  | none =>
    obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      callBif_both rows hb md pc safe hk reads notApply builtin back fa adm ahead hmod same
    exact ⟨tr', σ', h1, h2, h3, h4, h5, h6, fun h => h7.trans h, h8⟩
  | some t =>
    obtain ⟨tb, ht, nop⟩ := edge t rfl
    exact callBif_both_edge rows hb md pc safe hk ht nop reads notApply builtin back fa adm ahead hmod same

/-- **A paired `CallBif` with an exception edge that raised**: the source leaves by the edge, with the events the
machine's call showed. -/
theorem callBif_both_threw {σ : State World} {σt : MachEv.State World}
    (all : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args (some t)))
    (ht : X.f.blocks.val[t.val]? = some tb) (nop : tb.params.val = []) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {arity : Nat} {us : List FullVal} {e : Exception}
    (threw : BifThrew X.arch X.prog X.runtime σt tr w₁ argWord m.val fn.val arity us e)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm m.val fn.val arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧ eraseInternalEvents tr' = eraseInternalEvents tr ∧
      RaisedStep X σ σ' ∧ Called X.runtime σ σ' m.val fn.val vs ∧ σ'.stack = σ.stack ∧
      (σ.frame.handlers = [] → σ'.frame.handlers = []) ∧ Gains X.code (some e) σ σ' := by
  obtain ⟨-, pending, f, -⟩ := ahead
  obtain ⟨ans, evs⟩ := threw.answer fa adm f (hmod.trans md.symm) same
  have hcb := callBif_of_outcome (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  obtain ⟨tr', σ', hs, er, hpc, -, hmd, hw, hmb, hpid, hst, hct⟩ :=
    callBif_edge_raises X.runtime rows hb hk ht nop ⟨md, pc⟩ safe reads notApply builtin hcb
  have gains : Gains X.code (some e) σ σ' := by
    intro h x hx
    rcases hct _ hx with h1 | ⟨edge, hT, he, h1⟩
    · exact .inl h1
    · cases h1
      refine .inr ⟨rfl, ?_⟩
      have lp := landPos_of_target all hT
      rw [he, ← hpc, ← md, ← hmd] at lp
      exact lp
  exact ⟨tr', σ', hs, by rw [er, evs], .inl ⟨b, k, sb, dst, m, fn, args, t, vs, e, _, _, _, hb, hk, pc, reads, hcb, notApply,
    builtin, BeamcProofs.Top.resumeStep_next hs⟩, ⟨hw, hmb, hpid⟩, hst,
    callBif_edge_handlers rows hb md pc hk ht nop reads hs, gains⟩

/-- **`callBif_both_edge` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path). -/
theorem callBif_both_edge_sync {σsync : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σsync.currentModule = X.m)
    (pc : σsync.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σsync) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args (some t)))
    (ht : X.f.blocks.val[t.val]? = some tb) (nop : tb.params.val = []) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σsync.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (sameWorld : σsync.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σsync = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args (some t)) σsync σ' ∧
      Called X.runtime σsync σ' m.val fn.val vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σsync.stack ∧
      (σsync.frame.handlers = [] → σ'.frame.handlers = []) ∧ σ'.frame.caught = σsync.frame.caught := by
  have hus : us = vs := argsRepr_functional back.repr same
  have st : X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs = (.returned v, w₁, tr) := by
    rw [sameWorld, md, ← hmod, ← hus]; exact back.step
  have ans : (X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs).1 = .returned v := by
    rw [st]
  obtain ⟨tr', σ', hs, er, hpc, hregs, hmd, hw, hmb, hpid, hst, hct⟩ :=
    callBif_edge_returns X.runtime rows hb hk ht nop ⟨md, pc⟩ safe reads notApply builtin
      (callBif_of_outcome (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans)
  refine ⟨tr', σ', hs, ⟨hmd, hpc, fun h => ?_, fun d hd => ?_, ?_, (by intros; simp), (by intros; simp)⟩,
    ⟨hw, hmb, hpid⟩, ⟨v, ?_, back.word⟩, by rw [er, st], hst,
    callBif_edge_handlers rows hb md pc hk ht nop reads hs, hct⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, hregs⟩
  · exact safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs)
  · rw [hregs]; simp [RegFile.write]

/-- **`callBif_both_any` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path). -/
theorem callBif_both_any_sync {σsync : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σsync.currentModule = X.m)
    (pc : σsync.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σsync) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
    (edge : ∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t →
      ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [])
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args fail)) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σsync.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (sameWorld : σsync.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σsync = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args fail) σsync σ' ∧
      Called X.runtime σsync σ' m.val fn.val vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σsync.stack ∧
      (σsync.frame.handlers = [] → σ'.frame.handlers = []) ∧ σ'.frame.caught = σsync.frame.caught := by
  cases fail with
  | none =>
    obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      callBif_both_sync rows hb md pc safe hk reads notApply builtin back sameWorld hmod same
    exact ⟨tr', σ', h1, h2, h3, h4, h5, h6, fun h => h7.trans h, h8⟩
  | some t =>
    obtain ⟨tb, ht, nop⟩ := edge t rfl
    exact callBif_both_edge_sync rows hb md pc safe hk ht nop reads notApply builtin back sameWorld hmod same

/-- **`callBif_both_threw` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path). -/
theorem callBif_both_threw_sync {σsync : State World} {σt : MachEv.State World}
    (all : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σsync.currentModule = X.m)
    (pc : σsync.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σsync) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args (some t)))
    (ht : X.f.blocks.val[t.val]? = some tb) (nop : tb.params.val = []) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σsync.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {arity : Nat} {us : List FullVal} {e : Exception}
    (threw : BifThrew X.arch X.prog X.runtime σt tr w₁ argWord m.val fn.val arity us e)
    (sameWorld : σsync.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σsync = .next tr' σ' ∧ eraseInternalEvents tr' = eraseInternalEvents tr ∧
      RaisedStep X σsync σ' ∧ Called X.runtime σsync σ' m.val fn.val vs ∧ σ'.stack = σsync.stack ∧
      (σsync.frame.handlers = [] → σ'.frame.handlers = []) ∧ Gains X.code (some e) σsync σ' := by
  have hus : us = vs := argsRepr_functional threw.repr same
  have st : X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs = (.raised e, w₁, tr) := by
    rw [sameWorld, md, ← hmod, ← hus]; exact threw.step
  have ans : (X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs).1 = .raised e := by
    rw [st]
  have hcb := callBif_of_outcome (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  obtain ⟨tr', σ', hs, er, hpc, -, hmd, hw, hmb, hpid, hst, hct⟩ :=
    callBif_edge_raises X.runtime rows hb hk ht nop ⟨md, pc⟩ safe reads notApply builtin hcb
  have gains : Gains X.code (some e) σsync σ' := by
    intro h x hx
    rcases hct _ hx with h1 | ⟨edge, hT, he, h1⟩
    · exact .inl h1
    · cases h1
      refine .inr ⟨rfl, ?_⟩
      have lp := landPos_of_target all hT
      rw [he, ← hpc, ← md, ← hmd] at lp
      exact lp
  exact ⟨tr', σ', hs, by rw [er, st], .inl ⟨b, k, sb, dst, m, fn, args, t, vs, e, _, _, _, hb, hk, pc, reads, hcb,
    notApply, builtin, BeamcProofs.Top.resumeStep_next hs⟩, ⟨hw, hmb, hpid⟩, hst,
    callBif_edge_handlers rows hb md pc hk ht nop reads hs, gains⟩

end

/-- **`CallEnd`'s raised half**: from `callBif_both_threw`. `held` as in `callBack_callBif`: a register that holds the
call's result holds the returned word. -/
theorem callRaised_callBif {X : CutCtx World} {R' : SsaSym.W.Reads} {st2 : certcheck_mach.MState}
    {res : List Std.U32} {σ1 σ' : State World} (row : RaisedStep X σ1 σ') {ret : BitVec 64} (nv : ret = theNonValue)
    (held : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret) : CallRaised X R' st2 res σ1 σ' :=
  ⟨row, fun r hr q hq => (held r hr q hq).trans nv⟩

end BeamcProofs.CertCheck.BifReturn
