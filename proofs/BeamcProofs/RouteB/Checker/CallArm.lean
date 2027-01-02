import BeamcProofs.RouteB.Checker.CallPush
import BeamcProofs.RouteB.Checker.CallResume
import BeamcProofs.RouteB.Checker.OwnCheck
import BeamcProofs.RouteB.Checker.RtcallArm

/-!
# `StepW`'s `.call` clause (CUT-P-CALLEE, WHOLE-STACK; LV)

At a `CallFunc` of a compiled function the source runs silently to its `CallDirect` of the same function
(`CallVals.call_vals`) and both sides enter the callee, the caller's `Kont` pushed: the callee's entry cut has its
contract (`TailArm.entered_contract`), and the caller resumes with what `CallResume.resume_ok` promises.

* `call_edge`: the machine's step at a `CallFunc`;
* `call_mem`: the pushed return address changes no word of the heap view and no `ctx` word (`Separated`);
* `src_call`: the source moves at a call of a listed path;
* `call_arm`: the clause.

Named premises besides `TailArm.tail_arm`'s: `rs` (`CallPush.RunSite`: the frames at the call, CALLEE-FRAME-GEO), `sep`
(the machine is separated at the call), `heap` (its regions at the callee's entry) and `resume` (`resume_ok`).
-/

namespace BeamcProofs.RouteB.Checker.CallArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallVals (callCont)
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutFrame (cutFrame_entry cutHeap_of)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.TailVals (argAt entered)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps (CutAt)
open BeamcProofs.RouteB.Checker.EntryCsrOf
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.TailArm
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.SsaSym (TyIs WfTyped Sigs)
open BeamcProofs.SsaSym.Ext (ResVia ProcKeep)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The machine's side -/

section Edge
variable {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {tbl : MachEv.AbiTable World}
  {runtime : Runtime World}

/-- **At a `CallFunc` the machine enters the callee**, its return address and frame record pushed. -/
theorem call_edge {s s' : MachEv.State World} {tr : Trace} {f n : U32}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f n)) (hth : tbl.thunkOf f.val = none)
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat ∧
      ∃ m', MachEv.CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f.val) m' ∧
        s' = { s with m := m', func := f.val, entered := false,
                      frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames } := by
  cases e with
  | callFunc _ hop' _ _ room post =>
    rw [hop] at hop'
    cases hop'
    exact ⟨room, _, post, rfl⟩
  | localOp _ hops h _ =>
    exfalso
    simp only [MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc => exfalso; simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
  | _ => exfalso; simp_all

/-- **The pushed return address changes no word of the heap view and no `ctx` word**: it lies in the live stack's
reservation, below SP. -/
theorem call_mem {s : MachEv.State World} {ra : BitVec 64} {env : MachConsts} {m' : MState} {f : Nat}
    {fr : List MachFrame} (sep : MachEv.Separated arch abi s) (push : arch.raReg = none → arch.raPush = 8)
    (room : s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    (top : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat) (post : MachEv.CallPost arch ra s.m env m')
    (heap : m'.regs arch.heapReg = s.m.regs arch.heapReg) :
    MachEv.heapView arch prog { s with m := m', func := f, entered := false, frames := fr } =
        MachEv.heapView arch prog s ∧
      ∀ x, MachEv.CtxReal abi x → m'.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff x)) =
        s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff x)) := by
  obtain ⟨-, hmem, -⟩ := post
  obtain ⟨hh, hy, hc, -⟩ := sep
  cases hr : arch.raReg with
  | some r =>
    rw [hr] at hmem
    exact ⟨MachEv.heapView_congr hmem.2 rfl heap, fun _ _ => by rw [hmem.2]⟩
  | none =>
    rw [hr] at hmem
    simp only at hmem
    have h8 := push hr
    have hsub : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat + 8 = (s.m.regs arch.spReg).toNat := by
      rw [h8] at room ⊢
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (s.m.regs arch.spReg).isLt
      omega
    have := (s.m.regs arch.spReg).isLt
    refine ⟨MachEv.heapView_write_outside hmem rfl heap (by omega) ?_, fun x hx => ?_⟩
    · rcases hy with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    · obtain ⟨nw, -, h⟩ := hc x hx
      rw [hmem]
      refine read64_write64_far _ _ _ _ (CalleeEntry.far_of_apart (by omega) nw ?_)
      omega

end Edge

/-! ## The clause -/

variable {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **A call of a compiled function is a barrier the source moves at.** -/
theorem barrierAt_call {s : opt_verify.seg.Segment} {n : Nat} (h : kindOfStep s n = .call) :
    BeamcProofs.CertCheck.CutShape.barrierAt s n = true := by
  unfold kindOfStep at h
  unfold BeamcProofs.CertCheck.CutShape.barrierAt
  cases hs : s.steps.val[n]? with
  | none => rw [hs] at h; cases h
  | some stp =>
    rw [hs] at h
    simp only at h ⊢
    cases hk : stp.kind with
    | Barrier b r1 r2 v =>
      simp only [hk] at h ⊢
      split at h
      · next h1 =>
        subst h1
        unfold certcheck_mach.path_check.B_CALL_DIRECT mach_verify.segprod.B_BIFCMP
        decide
      · split at h <;> cases h
    | End =>
      simp only [hk] at h
      split at h <;> cases h
    | _ => simp only [hk] at h; cases h

/-- **At a call of a listed path the source moves.** -/
theorem src_call {g : Nat} (F : FnFacts P g) (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g)
    {i : Nat} (hl : i < p.shape.len) (hk : P.kind g p i = .call) : p.shape.src i = true :=
  RtcallArm.src_of_kind F tr segs hp hl hk barrierAt_call

/-- **`StepW`'s `.call` clause**, parameterized by the continuation's optional exception handler `h`:
when `h = some xh`, the caller supplies `LocalCheck` at the call site (for `StackK`) and `LandPos` at
the handler landing (for `StackLand`). -/
theorem call_arm_with (Sh : P.Shared) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {row : MachEv.AbiRow} (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog) (ck : CallKeeps P.arch)
    (push : P.arch.raReg = none → P.arch.raPush = 8)
    (ah : ∀ r ∈ P.arch.cArgs, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r)
    (hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i) (xr : 16 ≤ mabi.xRegs)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) {f n : U32}
    (hc : c.op = .CallFunc f n) (nt : P.tbl.thunkOf f.val = none) (hf' : f.val < P.nfun)
    (ec : EntryCut (P.X f.val) (P.entry f.val)) (ea : EntryAbiCtx (P.X f.val) mabi) {sigs : Sigs}
    (wf : WfTyped sigs (P.X f.val).f) (sig : sigs.params f = some (P.X f.val).f.param_types.val)
    (sigr : sigs.rets f = some (P.X f.val).f.ret_types.val)
    (hrs : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {eC : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    (rs : RunSite P.arch P.prog (movePc (R.T.st k.1) c.pos.val))
    (sep : MachEv.Separated P.arch mabi (movePc (R.T.st k.1) c.pos.val))
    (hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr) (hcx : (R.T.st k.1).m.regs P.arch.ctxReg = pin.ctx)
    {Q : State World → Prop} {tr1 tr2 : Trace}
    (run : ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (er2 : eraseInternalEvents tr2 = []) (pk : ProcKeep σs σ1)
    (still : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs → BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σ1)
    {ds : List BeamcCore.Opt.ssa.ValId} {h : Option Handler}
    (hlc : h.isSome = true → LocalCheck P (R.T.st k.1).func c.pos.val)
    (hnlc : h = none → ¬ MacroBounds.LocalCheckOrLabel P (R.T.st k.1).func c.pos.val)
    (hlp : ∀ x, h = some x → BeamcProofs.CertCheck.CaughtPos.LandPos P.code x.kind
      ⟨σ1.advance.frame.point.modAtom, x.target⟩)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr2 (entered (P.X g).runtime
      { σ1 with stack := { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := h } :: σ1.stack }
      (P.X f.val).m (P.X f.val).base vs))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    {ps ts : List BeamcCore.Opt.ssa.ValType} (hps : sigs.params f = some ps) (hts : sigs.rets f = some ts)
    (tyd : List.Forall₂ (TyIs (P.X g).f) ds ts) (one : ds.length ≤ 1) (hlen : vs.length = ps.length)
    (hle : vs.length ≤ c.pB.ri.args.val.length + 16)
    (repr : ∀ j (h1 : j < ps.length) (h3 : j < vs.length),
      LaneRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ps[j] (argAt c.pB.ri.args.val pin (R.T.st k.1).m j) vs[j])
    {cc k0 : Nat} {ch : List Nat} (trav : R.Trav g cc k0 (ch.length - 1) k)
    (resume : ResumeOk P mabi R row ⟨g, cc, ch, eC, pin, k0, k, movePc (R.T.st k.1) c.pos.val,
      { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := h }⟩)
    (hrg : EntryRegions (P.X f.val) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.cut f.val (P.entry f.val))) σs' k' := by
  obtain ⟨hs, hcs, pend⟩ := hs
  obtain ⟨rfl, hcut, ⟨i, hki, hk', hin, hsi⟩, fin⟩ := StepArm.enter_arm (Stack := StackR P mabi R row) hRB hC hU h0 hz
    thunk T CL hop he br hf a (.inl ⟨n, hc⟩) nt hf' ⟨ec.lt, ec.pc0⟩
  have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.CallFunc f n) := by
    have h : opOf P (R.T.st i) = some c.op := call_opAt c (by rw [hsi]; exact hf ▸ T.code) (by rw [hsi]; rfl)
    rw [hc] at h
    exact h
  have e := R.T.step i hin
  rw [← hk', hsi] at e
  rw [hsi] at hopi
  obtain ⟨room, m', post, hs'⟩ := call_edge hopi nt e
  have pend' : Pend P R (⟨g, cc, ch, eC, pin, k0, k, movePc (R.T.st k.1) c.pos.val,
      { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := h }⟩ :: ks) k'.1 :=
    pend_call nr hRB hop he hk' (congrArg (fun s => s.frames.length) hsi)
      (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (congrArg (fun s => s.frames.length) hs').symm) rfl hg trav rfl pend
  generalize R.T.st k'.1 = s' at e hs' hrg heap fin ⊢
  generalize hσt : R.T.st k.1 = σt at *
  have hregs : ∀ r, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r → s'.m.regs r = σt.m.regs r :=
    fun r hr => by rw [hs']; exact post.2.2.1 r hr.1 hr.2.1 hr.2.2
  have hheap := hregs _ (ck _ (.inr (.inr rfl)))
  have top : ((movePc σt c.pos.val).m.regs P.arch.spReg).toNat ≤ (movePc σt c.pos.val).stackTop.toNat := by
    have := chain_le rs.chain.2
    omega
  obtain ⟨hv, hw⟩ := call_mem (prog := P.prog) (f := f.val)
    (fr := ⟨(movePc σt c.pos.val).func, (movePc σt c.pos.val).m.pc + 1, m'.regs P.arch.spReg⟩ :: σt.frames) sep push
    room top post (by rw [hs'] at hheap; exact hheap)
  have hfn : s'.func = f.val := by rw [hs']
  have hproc : s'.proc = σt.proc := by rw [hs']
  have hpc : s'.m.pc = 0 := by rw [hs']; exact post.2.2.2.1
  have hview : MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog σt := by
    rw [hs']
    exact hv.trans (MachEv.heapView_congr rfl rfl rfl)
  have hxw : ∀ j, j < 16 → s'.m.mem.read64 (s'.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg j))) =
      σt.m.mem.read64 (s'.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg j))) := by
    intro j hj
    rw [hs']
    exact hw (.xReg j) (show j < mabi.xRegs by omega)
  obtain ⟨e1, e2, -, e4, e5, -⟩ := Sh g hg
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := Sh f.val hf'
  rw [e4, e5] at step safe run
  rw [hps] at sig
  cases sig
  rw [hts] at sigr
  cases sigr
  have hlow := BeamcProofs.Top.resumeStep_next step
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
  obtain ⟨⟨hrunning, noexit⟩, sk, ahead, rc, nh, hd⟩ := hs
  have hcsr : EntryCsr P mabi (fun r => s'.m.regs r) (_ :: ks) s' :=
    entryCsr_call (fun r hr => ck r (.inl hr)) (by rw [hs']; exact post) (K := ⟨g, cc, ch, eC, pin, k0, k,
      movePc σt c.pos.val, { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := h }⟩) rfl rfl fc
      (fun i x b hi hx hl => by
        obtain ⟨h1, h2⟩ := slotsIn_of lay fc rs.chain i x b hi hx hl
        have lt := (movePc σt c.pos.val).stackTop.isLt
        have h := CalleeEntry.call_keep push room post b (by omega) (.inr h1)
        rw [hs']
        exact h)
      (by rw [hview]; exact viewLe_refl _)
      (by refine entryCsr_congr (t := σt) (fun _ _ => rfl) fc ?_ (fun _ _ => .of_mem rfl) hcs; exact viewLe_refl _)
  refine ⟨_, _, ?_, RetArm.srcPlus_snoc run hlow, fin _ _ (_ :: ks) _
    ⟨entered_contract (rs := c.pB.ri.args.val) (pin := pin) (σt := σt) ec ea wf x4 (by rw [x1]; exact hrs) hoff hlen hle
      (by rw [x1, x2]; exact hview) (fun r hr => hregs r (ah r (x1 ▸ hr))) (hctx.trans (by rw [hproc])) hxw
      (by rw [x1, x2]; exact repr) (hfn.trans x6.symm) hpc (by rw [x4, x5]; exact safe') (by rw [x1]; exact hrg),
      cutFrame_entry (List.getElem?_eq_getElem ec.lt) (ec.pc _)
        (by rw [x1]; exact ((hregs _ (ck _ (.inr (.inl rfl)))).trans (hcx.trans hctx)).trans (by rw [hproc])) rfl
        (by rw [hs']),
      by rw [x1, x2]; exact cutHeap_of heap.1 heap.2.1 heap.2.2⟩
    ⟨⟨by rw [hs']; exact hrunning, by rw [hproc]; exact noexit⟩, ?_, ?_, ?_⟩ hcsr pend' safe'⟩
  · show eraseInternalEvents (List.append tr1 tr2) = eraseInternalEvents ([] : Trace)
    exact (eraseInternalEvents_append tr1 tr2).trans (by rw [er, er2]; rfl)
  · refine stackK_call lay fc ck push sk rfl ?_ resume hopi nt e rs sep hlc (fun h' => by simpa [movePc, BeamcProofs.Spec.FullMachine.MState.goto] using hnlc h')
    show _ :: σ1.stack = _ :: σs.stack
    rw [pk.stack]
  · exact ahead.keep pk.world pk.mailbox pk.pid (by rw [hproc]) (by rw [hproc]) (by rw [hproc])
      (by rw [hview]; exact viewLe_refl _)
  · rw [hfn]
    have free : σ1.frame.caught = none := (still hd.pos).none_of_push step rfl
    refine ⟨⟨⟨ds, one, rfl, tyd⟩, rc⟩, ⟨rfl, fun q hq => ?_⟩, .of_none rfl fun q hq => ?_⟩ <;>
      have hq : q ∈ { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := h } :: σ1.stack := hq
    · have n1 := nh.keep pk.handlers pk.stack
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨n1.frame, fun x hx => hlp x hx⟩
      · exact n1.below q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact free
      · exact hd.clear.of_eq pk.stack q hq

/-- **`StepW`'s `.call` clause**, from the walk's position at the `CallFunc` (`a`) and what `CallVals.call_vals` and
`call_run` give there: `run` … `repr`. -/
theorem call_arm (Sh : P.Shared) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {row : MachEv.AbiRow} (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog) (ck : CallKeeps P.arch)
    (push : P.arch.raReg = none → P.arch.raPush = 8)
    (ah : ∀ r ∈ P.arch.cArgs, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r)
    (hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i) (xr : 16 ≤ mabi.xRegs)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) {f n : U32}
    (hc : c.op = .CallFunc f n) (nt : P.tbl.thunkOf f.val = none) (hf' : f.val < P.nfun)
    (ec : EntryCut (P.X f.val) (P.entry f.val)) (ea : EntryAbiCtx (P.X f.val) mabi) {sigs : Sigs}
    (wf : WfTyped sigs (P.X f.val).f) (sig : sigs.params f = some (P.X f.val).f.param_types.val)
    (sigr : sigs.rets f = some (P.X f.val).f.ret_types.val)
    (hrs : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {eC : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    (rs : RunSite P.arch P.prog (movePc (R.T.st k.1) c.pos.val))
    (sep : MachEv.Separated P.arch mabi (movePc (R.T.st k.1) c.pos.val))
    (hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr) (hcx : (R.T.st k.1).m.regs P.arch.ctxReg = pin.ctx)
    {Q : State World → Prop} {tr1 tr2 : Trace}
    (run : ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (er2 : eraseInternalEvents tr2 = []) (pk : ProcKeep σs σ1)
    (still : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs → BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σ1)
    {ds : List BeamcCore.Opt.ssa.ValId}
    (hnlc : ¬ MacroBounds.LocalCheckOrLabel P (R.T.st k.1).func c.pos.val)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr2 (entered (P.X g).runtime
      { σ1 with stack := callCont σ1 (ds.map (slot (P.X g).entry)) :: σ1.stack } (P.X f.val).m (P.X f.val).base vs))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    {ps ts : List BeamcCore.Opt.ssa.ValType} (hps : sigs.params f = some ps) (hts : sigs.rets f = some ts)
    (tyd : List.Forall₂ (TyIs (P.X g).f) ds ts) (one : ds.length ≤ 1) (hlen : vs.length = ps.length)
    (hle : vs.length ≤ c.pB.ri.args.val.length + 16)
    (repr : ∀ j (h1 : j < ps.length) (h3 : j < vs.length),
      LaneRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ps[j] (argAt c.pB.ri.args.val pin (R.T.st k.1).m j) vs[j])
    {cc k0 : Nat} {ch : List Nat} (trav : R.Trav g cc k0 (ch.length - 1) k)
    (resume : ResumeOk P mabi R row ⟨g, cc, ch, eC, pin, k0, k, movePc (R.T.st k.1) c.pos.val,
      callCont σ1 (ds.map (slot (P.X g).entry))⟩)
    (hrg : EntryRegions (P.X f.val) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.cut f.val (P.entry f.val))) σs' k' :=
  call_arm_with Sh hRB hC hU h0 hz thunk lay fc ck push ah hoff xr hg T CL hop he br hf a hc nt hf' ec ea wf sig
    sigr hrs hs nr rs sep hctx hcx run er er2 pk still (h := none) (fun hs => by cases hs) (fun _ => hnlc) (fun _ hx => by cases hx)
    step safe hps hts tyd one hlen hle repr trav resume hrg heap

/-- **`StepW`'s `.call` clause with a real exception handler (`callHandler = some xt.handler`)**:
derives `LocalCheck` from `own_check = ok true` (`OwnCheck.localCheck_of_own`) and `LandPos` from
`exceptionTarget = some xt` (`CaughtPos.landPos_of_target`). -/
theorem call_arm_handler (Sh : P.Shared) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {row : MachEv.AbiRow} (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog) (ck : CallKeeps P.arch)
    (push : P.arch.raReg = none → P.arch.raPush = 8)
    (ah : ∀ r ∈ P.arch.cArgs, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r)
    (hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i) (xr : 16 ≤ mabi.xRegs)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) {f n : U32}
    (hc : c.op = .CallFunc f n) (nt : P.tbl.thunkOf f.val = none) (hf' : f.val < P.nfun)
    (ec : EntryCut (P.X f.val) (P.entry f.val)) (ea : EntryAbiCtx (P.X f.val) mabi) {sigs : Sigs}
    (wf : WfTyped sigs (P.X f.val).f) (sig : sigs.params f = some (P.X f.val).f.param_types.val)
    (sigr : sigs.rets f = some (P.X f.val).f.ret_types.val)
    (hrs : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {eC : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    (rs : RunSite P.arch P.prog (movePc (R.T.st k.1) c.pos.val))
    (sep : MachEv.Separated P.arch mabi (movePc (R.T.st k.1) c.pos.val))
    (hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr) (hcx : (R.T.st k.1).m.regs P.arch.ctxReg = pin.ctx)
    {Q : State World → Prop} {tr1 tr2 : Trace}
    (run : ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (er2 : eraseInternalEvents tr2 = []) (pk : ProcKeep σs σ1)
    (still : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs → BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σ1)
    {ds : List BeamcCore.Opt.ssa.ValId} {edge : BeamcCore.Opt.ssa.BlockId} {xt : FullSsa.ExceptionTarget}
    (crest : BeamcProofs.CertCheck.SegprodTrace.Rest (P.W g).p0 c.pB)
    (hown : mach_verify.segprod.own_check c.pB (P.W g).mf c.pos = ok true)
    (rows : ∀ b, b < (P.X g).f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt (P.X g).names (P.X g).code (P.X g).m (P.X g).f
        (P.X g).base (P.X g).entry (P.X g).link b)
    (het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget (P.X g).f (P.X g).base edge = some xt)
    (hmod : σ1.advance.frame.point.modAtom = (P.X g).m)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr2 (entered (P.X g).runtime
      { σ1 with stack := { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := some xt.handler } :: σ1.stack }
      (P.X f.val).m (P.X f.val).base vs))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    {ps ts : List BeamcCore.Opt.ssa.ValType} (hps : sigs.params f = some ps) (hts : sigs.rets f = some ts)
    (tyd : List.Forall₂ (TyIs (P.X g).f) ds ts) (one : ds.length ≤ 1) (hlen : vs.length = ps.length)
    (hle : vs.length ≤ c.pB.ri.args.val.length + 16)
    (repr : ∀ j (h1 : j < ps.length) (h3 : j < vs.length),
      LaneRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ps[j] (argAt c.pB.ri.args.val pin (R.T.st k.1).m j) vs[j])
    {cc k0 : Nat} {ch : List Nat} (trav : R.Trav g cc k0 (ch.length - 1) k)
    (resume : ResumeOk P mabi R row ⟨g, cc, ch, eC, pin, k0, k, movePc (R.T.st k.1) c.pos.val,
      { callCont σ1 (ds.map (slot (P.X g).entry)) with callHandler := some xt.handler }⟩)
    (hrg : EntryRegions (P.X f.val) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.cut f.val (P.entry f.val))) σs' k' :=
  call_arm_with Sh hRB hC hU h0 hz thunk lay fc ck push ah hoff xr hg T CL hop he br hf a hc nt hf' ec ea wf sig
    sigr hrs hs nr rs sep hctx hcx run er er2 pk still (h := some xt.handler)
    (fun _ => by rw [hf]; exact OwnCheck.localCheck_of_own crest hown)
    (fun h' => by cases h')
    (fun x hx => by
      cases hx
      obtain ⟨_, _, _, -, hcode, -⟩ := Sh g hg
      rw [hmod]
      exact hcode ▸ BeamcProofs.CertCheck.CaughtPos.landPos_of_target rows het)
    step safe hps hts tyd one hlen hle repr trav resume hrg heap

end BeamcProofs.RouteB.Checker.CallArm
