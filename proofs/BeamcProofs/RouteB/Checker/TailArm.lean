import BeamcProofs.CertCheck.TailVals
import BeamcProofs.RouteB.Checker.CutBoot
import BeamcProofs.RouteB.Checker.EntryCsrOf
import BeamcProofs.RouteB.Checker.RetMach

/-!
# `StepW`'s `.tail` clause (CUT-P-ENDS, WHOLE-STACK; LV)

At a `TailJmpFunc` the source runs silently to its `TailCallDirect` of the same function (`TailVals.tail_vals`) and
both sides enter the callee in the place of the running function: the callee's entry cut has its contract
(`CutBoot.entry_contract`), and the stack of pending calls is the same.

* `tail_kept`: the jump keeps what is kept of the pending caller. At the jump the frame is down (`down`), so a register
  root of the caller is in its register before and after;
* `retChain_of`: the callee returns what the running function does (`TermTyped`);
* `tail_arm`: the clause.

Named premises: `down` (the stack pointer is at the entry's at a tail jump; the cut route's structural check,
`cert.rs` `TailJmpFunc => !d`, #1933, and `RunFrames.FrInv`), `hrg` (the zones at the callee's entry; CUT-P-ENDS), `heap`
(its regions there), the callee's signature (`sig`: `sigs` is the program's) and its entry's facts (`EntryCut`, `EntryAbiCtx`), and what
`TailVals.tail_run` asks of the link (`callee`, `export_`).
-/

namespace BeamcProofs.RouteB.Checker.TailArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutFrame (cutFrame_entry cutHeap_of)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.TailVals (argAt entered charge_erase)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps (CutAt)
open BeamcProofs.RouteB.Checker.EntryCsrOf
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.SsaSym (TyIs WfTyped Sigs)
open BeamcProofs.SsaSym.Ext (ResVia ProcKeep)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## The machine's side -/

section Kept
variable {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **A tail jump keeps what is kept of the pending caller**, from a state whose frame is down. -/
theorem tail_kept {s t t' : MachEv.State World} (h : Kept arch abi prog s t) (down : upOf arch s t = false)
    (frames : t'.frames = t.frames) (proc : t'.proc = t.proc) (mem : t'.m.mem = t.m.mem)
    (regs : ∀ r, r ∉ arch.havoc → t'.m.regs r = t.m.regs r) (sp : arch.spReg ∉ arch.havoc)
    (rg : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨ ∃ i, MachEv.FLoc.reg r ∈ rowAt prog s i) →
      r ∉ arch.havoc)
    (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo) : Kept arch abi prog s t' := by
  have up' : upOf arch s t' = false := by
    unfold upOf at down ⊢
    rw [regs _ sp]
    exact down
  refine ⟨frames.trans h.frames, ?_, lims.1.trans h.lims.1, lims.2.trans h.lims.2⟩
  have sf := h.soFar
  rw [down] at sf
  rw [up']
  have view : MachEv.heapView arch prog (frameView false t') = MachEv.heapView arch prog (frameView false t) :=
    MachEv.heapView_congr (s := frameView false t) (s' := frameView false t') mem proc
      (regs _ (rg _ (.inr (.inr (.inl rfl)))))
  refine ⟨(regs _ (rg _ (.inr (.inl rfl)))).trans sf.ctx, ?_, fun a ha h8 => ?_, fun i x v hi hx hv => ?_, ?_, ?_⟩
  · show t'.proc.ctxAddr = _
    rw [proc]
    exact sf.ctxAddr
  · show t'.m.mem.read64 _ = _ ∨ _
    rw [mem]
    exact sf.stack a ha h8
  · have h0 := sf.roots i x v hi hx hv
    have loc : lvlLoc arch prog (frameView false t') 1 i x = lvlLoc arch prog (frameView false t) 1 i x := by
      cases x <;> simp [lvlLoc, MachEv.frameLoc, MachEv.youngerFrames, frameView, frames]
    rw [view, loc]
    have rd : (frameView false t').read (lvlLoc arch prog (frameView false t) 1 i x) =
        (frameView false t).read (lvlLoc arch prog (frameView false t) 1 i x) := by
      cases hl : lvlLoc arch prog (frameView false t) 1 i x with
      | slot b =>
        show t'.m.mem.read64 b = t.m.mem.read64 b
        rw [mem]
      | reg r =>
        have hxr : x = .reg r := by
          cases x with
          | slot off => simp [lvlLoc, MachEv.frameLoc] at hl
          | reg r' =>
            simp only [lvlLoc, MachEv.frameLoc, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hl
            split at hl
            · cases hl
            · cases hl; rfl
        exact regs r (rg r (.inr (.inr (.inr ⟨i, hxr ▸ hx⟩))))
    rw [rd]
    exact h0
  · have h0 := sf.procs
    rw [view]
    simp only [frameView, Bool.false_eq_true, ↓reduceIte, proc] at h0 ⊢
    exact h0
  · have h0 := sf.slim
    unfold StackLim MachEv.ctxWord at h0 ⊢
    simp only [frameView, Bool.false_eq_true, ↓reduceIte, proc, mem, lims.2] at h0 ⊢
    exact h0

end Kept

/-! ## The callee -/

/-- **The callee returns what the running function does.** -/
theorem retChain_of {g g' : Nat} (h : (P.X g).f.ret_types.val = (P.X g').f.ret_types.val) :
    ∀ {ks : List (Kont World)}, RetChain P ks g → RetChain P ks g'
  | [], c => by
    show (P.X g').f.ret_types.val = _
    rw [← h]; exact c
  | _ :: _, c => ⟨h ▸ c.1, c.2⟩

/-- **What the acceptance says of a function's entry cut** (`BootAccept.checkMach_entry`): it is block 0 at op 0, its
contract is `entry_ok`'s, and no cut has invariant facts. -/
structure EntryCut (X : CutCtx World) (e : Nat) : Prop where
  facts : ∀ i (hi : i < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[i]).facts.val = []
  lt : e < X.cert.cut.cuts.val.length
  block : ∀ h : e < X.cert.cut.cuts.val.length, (X.cert.cut.cuts.val[e]).2.val = 0
  pc : ∀ h : e < X.cert.cut.cuts.val.length, (X.cert.cut.cuts.val[e]).1.val = 0
  len : e < X.cert.contracts.val.length
  ok : ∀ h : e < X.cert.contracts.val.length,
    certcheck_mach.path_check.entry_ok X.f (X.cert.contracts.val[e]) X.abi = .ok true

theorem EntryCut.pc0 {X : CutCtx World} {e : Nat} (h : EntryCut X e) : cutPc X e = 0 := by
  simp [cutPc, labelStart, List.getElem?_eq_getElem h.lt, h.pc h.lt]

/-- **The callee's contract at a machine that has just entered it**, with its arguments' words as the caller's machine
had them (`argAt` at `σt`): `regs` and `xw` carry them over the edge, a call's (its return address may be in memory)
or a tail jump's. -/
theorem entered_contract {X : CutCtx World} {e : Nat} (ec : EntryCut X e) (ea : EntryAbiCtx X mabi) {sigs : Sigs}
    (wf : WfTyped sigs X.f) {runtime : Runtime World} (hrun : X.runtime = runtime) {rs : List U8} {pin : EntryPin}
    (hrs : rs.map (·.val) = X.arch.cArgs)
    (hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i)
    {σ1 : State World} {σt s0 : MachEv.State World} {vs : List FullVal}
    (hlen : vs.length = X.f.param_types.val.length) (hle : vs.length ≤ rs.length + 16)
    (view : MachEv.heapView X.arch X.prog s0 = MachEv.heapView X.arch X.prog σt)
    (regs : ∀ r ∈ X.arch.cArgs, s0.m.regs r = σt.m.regs r) (hctx : pin.ctx = s0.proc.ctxAddr)
    (xw : ∀ i, i < 16 → s0.m.mem.read64 (s0.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) =
      σt.m.mem.read64 (s0.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))))
    (repr : ∀ j (h1 : j < X.f.param_types.val.length) (h3 : j < vs.length),
      LaneRepr (MachEv.heapView X.arch X.prog σt) X.f.param_types.val[j] (argAt rs pin σt.m j) vs[j])
    (hf : s0.func = X.func) (ht : s0.m.pc = 0)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) (entered runtime σ1 X.m X.base vs))
    (hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr) :
    CutContract X (fun k => s0.m.regs k) ⟨s0.m.regs X.arch.spReg, s0.proc.ctxAddr,
      MachEv.heapView X.arch X.prog s0⟩ e (entered runtime σ1 X.m X.base vs) s0 := by
  obtain ⟨⟨blk, hblk, tys⟩, -⟩ := wf
  obtain ⟨b0, hb0, hps⟩ := ea.block0
  rw [hblk] at hb0
  cases hb0
  rw [hps] at tys
  obtain ⟨l1, ty⟩ := List.forall₂_iff_get.mp tys
  have hcl : X.arch.cArgs.length = rs.length := by rw [← hrs, List.length_map]
  refine entry_contract ec.facts ec.lt (ec.block _) (ec.pc _) ec.len (ec.ok _) ea (args := vs) rfl rfl rfl hf ht
    (hlen.trans l1.symm) (fun j id v hj hv => ?_) safe hrg
  obtain ⟨hje, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hjv, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  have hjp : j < X.f.param_types.val.length := by omega
  refine ⟨X.f.param_types.val[j], ty j hje hjp, ?_⟩
  have r := repr j hjp hjv
  rw [view]
  unfold argAt at r
  by_cases hlt : j < rs.length
  · rw [dif_pos hlt] at r
    rw [if_pos (by omega)]
    have hg : X.arch.cArgs[j]? = some rs[j].val := by
      rw [← hrs, List.getElem?_map, List.getElem?_eq_getElem hlt]
      rfl
    have hgd : X.arch.cArgs.getD j 0 = rs[j].val := by rw [List.getD_eq_getElem?_getD, hg]; rfl
    rw [hgd, regs _ (List.mem_of_getElem? hg)]
    exact r
  · rw [dif_neg hlt] at r
    rw [if_neg (by omega)]
    show LaneRepr _ _ (s0.m.mem.read64 (s0.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg _)))) _
    rw [xw _ (by omega), hoff _ (by omega), ← hctx, hcl]
    exact r

/-! ## The clause -/

variable {R : WRun P mabi}

/-- **`StepW`'s `.tail` clause**, from the walk's position at the `TailJmpFunc` (`a`) and what `TailVals.tail_vals` and
`tail_run` give there: `run` … `csrs`. -/
theorem tail_arm (Sh : P.Shared) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {row : MachEv.AbiRow} (fc : FrameCert P.arch P.prog) (ck : CallKeeps P.arch)
    (sph : P.arch.spReg ∉ P.arch.havoc) (ah : ∀ r ∈ P.arch.cArgs, r ∉ P.arch.havoc)
    (hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) {f : U32}
    (hc : c.op = .TailJmpFunc f) (nt : P.tbl.thunkOf f.val = none) (hf' : f.val < P.nfun)
    (ec : EntryCut (P.X f.val) (P.entry f.val)) (ea : EntryAbiCtx (P.X f.val) mabi) {sigs : Sigs}
    (wf : WfTyped sigs (P.X f.val).f) (sig : sigs.params f = some (P.X f.val).f.param_types.val)
    (sigr : sigs.rets f = some (P.X f.val).f.ret_types.val)
    (hrs : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {eC : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    (down : ∀ K ∈ ks.head?, upOf P.arch K.call (R.T.st k.1) = false)
    (hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr) (hcx : (R.T.st k.1).m.regs P.arch.ctxReg = pin.ctx)
    {Q : State World → Prop} {tr1 tr2 : Trace}
    (run : ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (er2 : eraseInternalEvents tr2 = []) (pk : ProcKeep σs σ1)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
      .next tr2 (entered (P.X g).runtime σ1 (P.X f.val).m (P.X f.val).base vs))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    {ps : List BeamcCore.Opt.ssa.ValType} (hps : sigs.params f = some ps)
    (hrets : sigs.rets f = some (P.X g).f.ret_types.val) (hlen : vs.length = ps.length)
    (hle : vs.length ≤ c.pB.ri.args.val.length + 16)
    (repr : ∀ j (h1 : j < ps.length) (h3 : j < vs.length),
      LaneRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ps[j] (argAt c.pB.ri.args.val pin (R.T.st k.1).m j) vs[j])
    (csrs : ∀ r ∈ P.arch.csrs, (R.T.st k.1).m.regs r = eC r)
    (hrg : EntryRegions (P.X f.val) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.cut f.val (P.entry f.val))) σs' k' := by
  obtain ⟨hs, hcs, pend⟩ := hs
  obtain ⟨rfl, hcut, ⟨i, hki, hk', hin, hsi⟩, fin⟩ := StepArm.enter_arm (Stack := StackR P mabi R row) hRB hC hU h0 hz
    thunk T CL hop he br hf a (.inr hc) nt hf' ⟨ec.lt, ec.pc0⟩
  have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.TailJmpFunc f) := by
    have h : opOf P (R.T.st i) = some c.op := call_opAt c (by rw [hsi]; exact hf ▸ T.code) (by rw [hsi]; rfl)
    rw [hc] at h
    exact h
  have e := R.T.step i hin
  rw [← hk'] at e
  have hcsr := entryCsr_tail (P := P) (mabi := mabi) (fun r hr => (ck r (.inl hr)).1) hsi hopi e csrs hcs
  obtain ⟨-, m', post, hs'⟩ := F0.step_tailFunc hopi e
  obtain ⟨pregs, pmem, ppc, -⟩ := post
  rw [hsi] at hs' pregs pmem
  have pend' := pend_hop nr hRB hop (Nat.le_of_eq (congrArg (fun s => s.frames.length) hs').symm) pend
  generalize R.T.st k'.1 = s' at hs' hrg heap hcsr fin ⊢
  generalize R.T.st k.1 = σt at *
  have hfn : s'.func = f.val := by rw [hs']
  have hproc : s'.proc = σt.proc := by rw [hs']
  have hfr : s'.frames = σt.frames := by rw [hs']
  have hmem : s'.m.mem = σt.m.mem := by rw [hs']; exact pmem
  have hregs : ∀ r, r ∉ P.arch.havoc → s'.m.regs r = σt.m.regs r := fun r hr => by rw [hs']; exact pregs r hr
  have hpc : s'.m.pc = 0 := by rw [hs']; exact ppc
  have hview : MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog σt :=
    MachEv.heapView_congr hmem hproc (hregs _ (ck _ (.inr (.inr rfl))).1)
  obtain ⟨e1, e2, -, e4, e5, -⟩ := Sh g hg
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := Sh f.val hf'
  rw [e4, e5] at step safe run
  rw [hps] at sig
  cases sig
  rw [hrets] at sigr
  have hrt : (P.X g).f.ret_types.val = (P.X f.val).f.ret_types.val := Option.some.inj sigr
  have hlow := BeamcProofs.Top.resumeStep_next step
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
  obtain ⟨⟨hrunning, noexit⟩, sk, ahead, rc⟩ := hs
  rw [hf] at rc
  refine ⟨_, _, ?_, RetArm.srcPlus_snoc run hlow, fin _ _ ks _
    ⟨entered_contract (rs := c.pB.ri.args.val) (pin := pin) (σt := σt) ec ea wf x4 (by rw [x1]; exact hrs) hoff hlen hle
      (by rw [x1, x2]; exact hview) (fun r hr => hregs r (ah r (x1 ▸ hr))) (hctx.trans (by rw [hproc]))
      (fun _ _ => by rw [hmem])
      (by rw [x1, x2]; exact repr) (hfn.trans x6.symm) hpc (by rw [x4, x5]; exact safe') (by rw [x1]; exact hrg),
      cutFrame_entry (List.getElem?_eq_getElem ec.lt) (ec.pc _)
        (by rw [x1]; exact ((hregs _ (ck _ (.inr (.inl rfl))).1).trans (hcx.trans hctx)).trans (by rw [hproc])) rfl
        (by rw [hs']),
      by rw [x1, x2]; exact cutHeap_of heap.1 heap.2.1 heap.2.2⟩
    ⟨⟨by rw [hs']; exact hrunning, by rw [hproc]; exact noexit⟩, ?_, ?_, by rw [hfn]; exact retChain_of hrt rc⟩
    hcsr pend'⟩
  · show eraseInternalEvents (List.append tr1 tr2) = eraseInternalEvents ([] : Trace)
    exact (eraseInternalEvents_append tr1 tr2).trans (by rw [er, er2]; rfl)
  · refine ⟨stackW_keep sk.1 pk.stack hfr, ?_⟩
    cases ks with
    | nil => exact .nil _
    | cons K ks =>
      cases sk.2 with
      | cons top site at_ rest =>
        exact .cons (tail_kept top (down K rfl) hfr hproc hmem hregs sph (fun r hr => (regsOk_of fc ck K.call r hr).1)
          (by rw [hs']; exact ⟨rfl, rfl⟩)) site at_ rest
  · exact ahead.keep pk.world pk.mailbox pk.pid (by rw [hproc]) (by rw [hproc]) (by rw [hproc])
      (by rw [hview]; exact viewLe_refl _)

end BeamcProofs.RouteB.Checker.TailArm
