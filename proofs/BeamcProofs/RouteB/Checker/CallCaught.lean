import BeamcProofs.CertCheck.CallVals
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows
import BeamcProofs.RouteB.Checker.ResumeExc

/-!
# Caught direct calls (`CallDirect ... (some edge)`) on the proof side (STEP-RAISED; LV)

Purely additive bridge connecting `CallDirect ds f us (some edge)` to `CallArm.call_arm_handler`
and `ResumeExc.resumeExcOk_of_inv_call`, ready for `certcheck_mach.rs`'s `handler_edge_unrelated`
to admit direct calls under `try`/`catch`:

* `directCall_protectable`: every lowered `directCall` term is `Term.protectable = true`.
* `step_callDirect_caught`: at a `CallDirect ds f us (some edge)` row with
  `exceptionTarget = some xt` in a clean frame (`frame.handlers = []`), `FullSsa.step` equals
  `finishCaughtCall` wrapping `execTerm` of the lowered `directCall` term.
* `call_run_caught`: evaluating that `finishCaughtCall` enters the callee pushing literally
  `{ callCont σ dsts with callHandler := some xt.handler } :: σ.stack`, matching
  `CallArm.call_arm_handler`'s `step` premise.
* `resume_ok_with_exc`: combines the first four conjuncts of `CutWhole.ResumeOk` with
  `ResumeExc.resumeExcOk_of_inv_call` to produce `ResumeOk` for a pending call carrying a handler.
-/

namespace BeamcProofs.RouteB.Checker.CallCaught

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.CertCheck.CallMove (CallRuns CallStat)
open BeamcProofs.CertCheck.CallVals (callCont call_lower call_run)
open BeamcProofs.CertCheck.CutWalk (Inv LeftNone SlotOpens)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (Link blockPc exceptionTarget exec_caughtCall instrExt_caughtCall operand slot)
open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.RouteB.Checker (CPath Extends push)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.RaiseFrom (landed)
open BeamcProofs.RouteB.Checker.ResumeExc (ResumeExcOk resumeExcOk_of_inv_call)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.SsaSym.Ext (RowsAt)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim
open BeamcProofs.Top (SafeFrom)

variable {World : Type}

/-- Every term produced by `directCall` is protectable (`Term.protectable = true`). -/
theorem directCall_protectable {caller : Nat} {entry : List ssa.ValId} {link : Link}
    {c : ssa.FuncId} {us : List ssa.ValId} {dsts : List Nat} {t : FullSsa.Term}
    (h : directCall caller entry link c us (.keepMany dsts) = some t) : t.protectable = true := by
  obtain ⟨_, _, _, _, _, hshape⟩ := call_lower h
  rcases hshape with ⟨-, rfl | ⟨_, rfl⟩⟩ | ⟨-, rfl⟩ <;> rfl

/-- At a `CallDirect ds f us (some edge)` row with `exceptionTarget = some xt` in a clean frame
(`σ.frame.handlers = []`), `FullSsa.step` executes `caughtCall t xt`. -/
theorem step_callDirect_caught {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {b k : Nat} {sb : ssa.SsaBlock} {σ : State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    {ds us : alloc.vec.Vec ssa.ValId} {f : U32} {edge : ssa.BlockId}
    {xt : FullSsa.ExceptionTarget} {t : FullSsa.Term}
    (hk : sb.instrs.val[k]? = some (.CallDirect ds f us (some edge)))
    (het : exceptionTarget X.f X.base edge = some xt)
    (hd : directCall X.f.mod_atom.val X.entry X.link f us.val
      (.keepMany (ds.val.map (slot X.entry))) = some t)
    (clean : σ.frame.handlers = []) :
    FullSsa.step X.runtime X.code σ =
      finishCaughtCall σ xt.handler (execTerm X.runtime X.code
        { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] } t) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hrow : rw' = .ext (.caughtCall t xt) := by
    have hsucc : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry
        (.CallDirect ds f us none) X.link = some (.control t) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, hd]
    have hcc := instrExt_caughtCall (names := X.names) (resume := none)
      (i := .CallDirect ds f us (some edge)) (ordinary := .CallDirect ds f us none)
      (e := edge) (call := t) (handler := xt) rfl hsucc het
    exact Option.some.inj (lowered.symm.trans hcc)
  subst hrow
  rw [BeamcProofs.SsaSym.Ext.step_at (by rw [md, pc]; exact hcode k _ hrw)]
  exact exec_caughtCall X.runtime X.code σ t xt (directCall_protectable hd) clean

/-- Stepping a caught `CallDirect ds f us (some edge)` enters the callee pushing
`{ callCont σ dsts with callHandler := some xt.handler } :: σ.stack`, matching the `step` premise
of `CallArm.call_arm_handler`. -/
theorem call_run_caught {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {b k : Nat} {sb : ssa.SsaBlock} {σ : State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    {ds us : alloc.vec.Vec ssa.ValId} {f : U32} {edge : ssa.BlockId}
    {xt : FullSsa.ExceptionTarget} {t : FullSsa.Term}
    (hk : sb.instrs.val[k]? = some (.CallDirect ds f us (some edge)))
    (het : exceptionTarget X.f X.base edge = some xt)
    (hd : directCall X.f.mod_atom.val X.entry X.link f us.val
      (.keepMany (ds.val.map (slot X.entry))) = some t)
    (clean : σ.frame.handlers = [])
    (hmod : σ.currentModule = X.f.mod_atom.val)
    (export_ : ∀ m n a id cf pc', X.link.exportId m n a = some id → X.link.callee id = some (cf, pc') →
      X.code.exports m n a = .function pc' ∧ X.runtime.isApply m n a = false)
    (ns : execTerm X.runtime X.code
      { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] } t ≠ .stuck) :
    ∃ cf pc' vs, X.link.callee f = some (cf, pc') ∧
      cf.ret_types.val.length = (ds.val.map (slot X.entry)).length ∧
      (us.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) = some vs ∧
      FullSsa.step X.runtime X.code σ = .next (σ.charge X.runtime 1).1
        (entered X.runtime
          { σ with stack := { callCont σ (ds.val.map (slot X.entry)) with
              callHandler := some xt.handler } :: σ.stack }
          cf.mod_atom.val pc' vs) := by
  let σh : State World := { σ with frame := { σ.frame with handlers := [xt.handler] }, stack := [] }
  obtain ⟨cf, pc', vs, hl, hret, hread, hexec⟩ :=
    call_run (runtime := X.runtime) (code := X.code) hd (s := σh) hmod export_ ns
  refine ⟨cf, pc', vs, hl, hret, hread, ?_⟩
  rw [step_callDirect_caught rows hb md pc hk het hd clean]
  change finishCaughtCall σ xt.handler (execTerm X.runtime X.code σh t) = _
  rw [hexec]
  simp only [finishCaughtCall, entered, σh, callCont, State.charge, State.advance, State.atPc,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  simp [clean]

/-- Combines the four normal conjuncts of `CutWhole.ResumeOk` with `ResumeExc.resumeExcOk_of_inv_call`
to establish `ResumeOk` for a pending call carrying a real exception handler. -/
theorem resume_ok_with_exc {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {row : MachEv.AbiRow} (R0 : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows)
    {g c k0 i : Nat} (F : FnFacts P g) (S : CallStat (P.X g))
    {π : Nat → Nat} {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    {k : Kont World} (hkg : k.g = g) (hkc : k.c = c) (hkk0 : k.k0 = k0)
    (hch_len : k.ch.length = i + 1)
    (same : ∀ m < i + 1, shiftCh k.ch (fun _ => 0) m = push π i (p.choice i) m)
    {σs : State World}
    (hres : WCut.resume k.g k.c k.ch ∈ resumes P)
    (hln : LeftNone (P.X k.g) k.c (shiftCh k.ch (fun _ => 0)) k.ch.length)
    (hhomes : ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog k.call r = k.entryCsr r)
    (hnorm : ∀ kr, R.Returns k.kc kr → R.Trav k.g k.c k.k0 k.ch.length (kr, 0) →
      ∀ rest ts vs σs', SrcBack k rest vs σs' → SafeFrom (FullSsa.step P.runtime P.code) σs' →
        TgtBack P mabi row k (R.T.st kr) → ResTys P k ts →
        RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs →
        Inv (P.X k.g) (Callee.homeCsr P.arch P.prog (R.T.st kr)) k.pin (P.cm k.g k.k0)
          (P.ma k.g k.k0) (P.pw k.g k.k0) (P.W k.g) k.c (shiftCh k.ch (fun _ => 0)) k.ch.length σs'
          (R.T.st kr))
    (hI : Inv (P.X g) k.entryCsr k.pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.kc.1))
    (opens : ∀ kr, R.Returns k.kc kr → R.Trav g c k0 (i + 1) (kr, 0) →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st kr))
    (runs : ∀ xh, k.cont.callHandler = some xh →
      ∀ kr, R.Returns k.kc kr → R.Trav g c k0 (i + 1) (kr, 0) →
      ∀ rest e pr,
        TgtBack P mabi row k (R.T.st kr) →
        SafeFrom (FullSsa.step P.runtime P.code) ⟨landed k.cont xh e, rest, pr⟩ →
        TgtBack P mabi row k (R.T.st kr) →
        (R.T.st kr).m.pc = k.call.m.pc + 1 →
        (R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue →
        MachEv.ExcOf P.arch mabi P.prog (R.T.st kr) e →
        e.stacktrace = .nil →
        CallRuns (P.X g) k.entryCsr (Callee.homeCsr P.arch P.prog (R.T.st kr)) k.pin c
          (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i))
          i σs (R.T.st k.kc.1) (R.T.st kr) (fun _ σ' => σ' = ⟨landed k.cont xh e, rest, pr⟩)) :
    ResumeOk P mabi R row k :=
  ⟨hres, hln, hhomes, hnorm,
    resumeExcOk_of_inv_call (row := row) R0 gcG F S hp hx hl hsrc hkg hkc hkk0 hch_len same hI opens runs⟩

end BeamcProofs.RouteB.Checker.CallCaught
