import BeamcProofs.RouteB.Checker.GcStubSite

/-!
# What a pass through a cold stub leaves in place (GC-TGT, LV; x86-64)

`GcStubSite.site_grow` and the pending callers' half of the entry words ask of the machine's pass through a taken cold
stub (`StubPass.Pass`):

* `grown`: a stub that does not collect calls `GrowStack`; its ops before the call and after it move the pc alone
  (`Still`: a growth comes after nothing but labels; the producer's scan, #2272);
* `taken_back`: the machine is back in the function, SP and `ctx` kept (`OpenTgt.BackAtPc`);
* `pass_homes`: the words at the callee-saved registers' homes are the branch's where the call is made, and after the
  stub the ones the call left.
-/

namespace BeamcProofs.RouteB.Checker.StubStill

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt (BackAtPc)
open BeamcProofs.CertCheck.SegprodGcSiteDispatch (args_x86 argsApart_x86 labelsAgree_of noLabelNone_of)
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach
open BeamcProofs.CertCheck.SegprodGcStubTrack
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.GcStubSite (Taken)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.StubPass (Pass)
open BeamcProofs.RouteB.Checker.StubStays (regsAre_x86)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

/-! ## The scan -/

section Scan
variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {frame : I64}

/-- After the call a scan adds no save. -/
theorem saves_called {x y : mach_verify.segprod.StubScan} (h : Relation.ReflTransGen (ScanStep p mf frame) x y)
    (hx : x.called = true) : y.saves = x.saves := by
  induction h with
  | refl => rfl
  | tail hb hs ih => exact (scan_saves_called hs (scan_called_mono hs (scan_sp_called hb hx).1)).trans ih

/-- **What `stub_at` read** of the stub `sb` at label `l`: its scan up to the last jump. -/
structure Scanned (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (l : U32)
    (sb : mach_verify.segprod.Stub) (frame : I64) (i0 : Usize) (scE : mach_verify.segprod.StubScan) : Prop where
  frameIs : FrameIs p frame
  at_ : ScanAt p l i0
  run : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) scE
  jmp : mf.ops.val[scE.i.val]? = some (.Jmp sb.back)
  back : scE.back = opt_verify.seg.NONE
  called : scE.called = true
  sp : scE.sp = sb.sp
  collects : scE.collects = sb.collects
  apart : SavesApart scE.saves
  loads : ∀ y ∈ scE.loads.val, y ∈ scE.saves.val
  regs : sb.regs.val = scE.saves.val.map Prod.fst
  slots : sb.slots.val = scE.saves.val.map Prod.snd

theorem scanned_of {l : U32} {sb : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_at p mf l = ok (some sb)) : ∃ frame i0 scE, Scanned p mf l sb frame i0 scE := by
  obtain ⟨pos0, hpos, hnp, frame, hf0, hf1, i0, sc, hi0, hrun, -, hback, hbne, hsp, hcol, -, hreg, -, -, hls, hfin,
    hslots⟩ := stub_at_spec h
  obtain ⟨a, b, scE, h1, h2, h3, h4, h5, hbE, hE, h6⟩ :=
    BeamcProofs.CertCheck.SegprodGcStubTrack.scan_split hrun hback hbne
  obtain ⟨c5, -, -⟩ := scan_sp_called h5 h4
  obtain ⟨-, s6, k6⟩ := scan_sp_called h6 c5
  have es : sc.saves = scE.saves := saves_called h6 c5
  exact ⟨frame, i0, scE,
    { frameIs := ⟨hf0, hf1⟩
      at_ := ⟨pos0, hpos, hnp, hi0⟩
      run := (preScan_scan h1).trans (.head h2 h5)
      jmp := hE
      back := hbE
      called := c5
      sp := s6.symm.trans hsp
      collects := k6.symm.trans hcol
      apart := by rw [← es]; exact hfin
      loads := fun y hy => by rw [← es]; exact hls y ((scanStep_loads h6).subset hy)
      regs := by rw [← es]; exact hreg
      slots := by rw [← es]; exact hslots }⟩

/-- A stub's saved registers are registers: none is `NONE`. -/
theorem Scanned.small {l : U32} {sb : mach_verify.segprod.Stub} {i0 : Usize} {scE : mach_verify.segprod.StubScan}
    (h : Scanned p mf l sb frame i0 scE) : opt_verify.seg.NONE ∉ sb.regs.val := by
  rw [h.regs]
  intro hm
  obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
  have h256 := scan_saves_small h.run rfl x hx
  rw [hx1] at h256
  have upper : opt_verify.seg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt_verify.seg.NONE core.num.U32.MAX
    rfl
  omega

/-- **A stack growth in a cold stub comes after nothing but labels** (`segprod.rs` `stub_scan_op`, #2272: no argument
move and no save before it). -/
def Still (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  ∀ (p : mach_verify.segprod.Prod) (frame : I64) (a b : mach_verify.segprod.StubScan) (n : U32),
    ScanStep p mf frame a b → mf.ops.val[a.i.val]? = some (.GrowStack n) → a.moved = false ∧ a.saves.val = []

/-- The ops before a call that moved and saved nothing move the pc alone. -/
theorem pre_still {a b : mach_verify.segprod.StubScan} {m m' : MState} (h : PreRun p mf frame a m b m') :
    a.called = false → m.pc = a.i.val → b.moved = false → b.saves.val = [] →
      (a.moved = false ∧ a.saves.val = []) ∧ ∃ q, m' = m.goto q := by
  induction h with
  | @refl sc m => exact fun _ _ h1 h2 => ⟨⟨h1, h2⟩, m.pc, rfl⟩
  | @step sc sc1 sc2 m m1 m2 hs hc hst hr ih =>
    intro h0 hp hm hsv
    have p1 : m1.pc = sc1.i.val := preRun_pc (.step hs hc hst .refl) hp
    obtain ⟨⟨i1, i2⟩, q, e⟩ := ih hc p1 hm hsv
    obtain ⟨-, op, hop, hso⟩ := hs
    cases op with
    | Label x =>
      obtain ⟨-, keep, -, hmv⟩ := hso
      have e1 := step_label (by rw [hp]; exact hop) hst
      exact ⟨⟨hmv.symm.trans i1, by rw [← keep.saves]; exact i2⟩, q, by rw [e, e1]; rfl⟩
    | MovRR d s =>
      obtain ⟨-, -, -, -, hmv⟩ := hso
      rw [hmv] at i1
      cases i1
    | MovRI d imm =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmv⟩ := hso
      rw [hmv] at i1
      cases i1
    | Store src base off =>
      obtain ⟨-, -, -, -, hsv', -⟩ := hso
      rw [hsv'] at i2
      exact absurd i2 (by simp)
    | Load dst base off =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | CallRt sym k =>
      obtain ⟨-, -, hcl, -⟩ := hso
      rw [hc] at hcl
      cases hcl
    | GrowStack n =>
      obtain ⟨-, hcl, -⟩ := hso
      rw [hc] at hcl
      cases hcl
    | Jmp x =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | _ => exact hso.elim

/-- The ops after a call that restore nothing move the pc alone. -/
theorem post_still (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {a b : mach_verify.segprod.StubScan} {m m' : MState} (h : PostRun p mf frame a m b m') :
    a.called = true → m.pc = a.i.val → b.loads.val = [] → ∃ q, m' = m.goto q := by
  induction h with
  | @refl sc m => exact fun _ _ _ => ⟨m.pc, rfl⟩
  | @step sc sc1 sc2 m m1 m2 hs hb hj hst hr ih =>
    intro h0 hp hl
    have p1 : m1.pc = sc1.i.val := postRun_pc hla hnone (.step hs hb hj hst .refl) h0 hp
    obtain ⟨q, e⟩ := ih (scan_called_mono hs h0) p1 hl
    have l1 : sc1.loads.val = [] := by
      have := hr.loads_prefix
      rw [hl] at this
      exact List.prefix_nil.mp this
    obtain ⟨-, op, hop, hso⟩ := hs
    cases op with
    | Label x =>
      have e1 := step_label (by rw [hp]; exact hop) hst
      exact ⟨q, by rw [e, e1]; rfl⟩
    | Load dst base off =>
      obtain ⟨-, -, hld, -⟩ := hso
      rw [hld] at l1
      exact absurd l1 (by simp)
    | Jmp x => exact absurd hop (hj x)
    | MovRR d s =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | MovRI d imm =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | Store src base off =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | CallRt sym k =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | GrowStack n =>
      obtain ⟨hcl, -⟩ := hso
      rw [h0] at hcl
      cases hcl
    | _ => exact hso.elim
  | @hop sc sc1 sc2 m m1 m2 m3 l hs hb hj h1 h2 hr ih =>
    intro h0 hp hl
    have p2 : m2.pc = sc1.i.val := postRun_pc hla hnone (.hop hs hb hj h1 h2 .refl) h0 hp
    obtain ⟨q, e⟩ := ih (scan_called_mono hs h0) p2 hl
    obtain ⟨k, hk, e1⟩ := step_jmp (by rw [hp]; exact hj) h1
    have hk' : mf.ops.val[m1.pc]? = some (.Label l) := by
      rw [e1]
      exact hk
    have e2 := step_label hk' h2
    exact ⟨q, by rw [e, e2, e1]; rfl⟩

end Scan

/-! ## The pass -/

section Taken
variable {World : Type} {X : CutCtx World} {W : SegCalls} {σt σt' : MachEv.State World}
  {p : mach_verify.segprod.Prod} {l : U32} {sb : mach_verify.segprod.Stub}
  {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime World} {stt : Nat → MachEv.State World}
  {J pl : Nat} (T : Taken X W σt σt' p l sb thunkOf unpack exportOf runtime stt J pl) (hf : σt.func = X.func)
include T hf

/-- The machine at the stub's call is the branch's but for its registers and memory. -/
theorem at_call {frame : I64} {i0 : Usize} {scE a b : mach_verify.segprod.StubScan} {K : Nat}
    {cop : beamc_core.mach.MachOp} {mF : MState}
    (Ps : Pass Arch.x86 X.mabi X.prog (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime p W.mf
      frame i0 scE sb.back stt J K a b cop mF) :
    stt K = { σt with m := (stt K).m } ∧ (stt K).func = X.func := by
  have e : stt K = { σt with m := (stt K).m } := by
    have h := Ps.before
    rw [T.start] at h
    exact h
  exact ⟨e, by rw [e]; exact hf⟩

/-- **The row the machine takes at the stub's call.** -/
theorem call_row {frame : I64} {i0 : Usize} {scE a b : mach_verify.segprod.StubScan} {K : Nat}
    {cop : beamc_core.mach.MachOp} {mF : MState}
    (Ps : Pass Arch.x86 X.mabi X.prog (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime p W.mf
      frame i0 scE sb.back stt J K a b cop mF) :
    ∃ cal tr, (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).calleeAt X.prog (stt K).func
        (stt K).m.pc = some cal ∧ (cal = .rt .Yield ∨ cal = .rt .GcAlloc ∨ cal = .grow) ∧
      (cal = .grow ↔ ∃ n, cop = .GrowStack n) ∧
      MachEv.RowSat Arch.x86 X.mabi X.prog runtime
        (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).signals
        ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row cal) (stt K) tr (stt (K + 1)) := by
  obtain ⟨-, fK⟩ := at_call T hf Ps
  have hop : X.prog.opAt (stt K).func (stt K).m.pc = some cop := by
    have h := Ps.split.op
    rw [← Ps.atCall] at h
    rw [fK]
    simp [MachEv.Prog.opAt, T.ops, h]
  obtain ⟨tr, e⟩ := Ps.step
  rcases Ps.split.callAt with ⟨sym, rfl, hs, -⟩ | ⟨⟨n, rfl⟩, -⟩
  · have hcal : (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).calleeAt X.prog (stt K).func
        (stt K).m.pc = some (.rt sym) := by simp [MachEv.AbiTable.calleeAt, hop]
    refine ⟨_, tr, hcal, ?_, ?_, (BeamcProofs.Sim.F0.step_call' hcal e).2⟩
    · rcases hs with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · exact ⟨fun h => by cases h, fun ⟨_, h⟩ => by cases h⟩
  · have hcal : (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).calleeAt X.prog (stt K).func
        (stt K).m.pc = some .grow := by simp [MachEv.AbiTable.calleeAt, hop]
    exact ⟨_, tr, hcal, .inr (.inr rfl), ⟨fun _ => ⟨n, rfl⟩, fun _ => rfl⟩,
      (BeamcProofs.Sim.F0.step_call' hcal e).2⟩

/-- The machine's pass, with the scan the producer read. -/
theorem passed (hst : mach_verify.segprod.stub_at p W.mf l = ok (some sb)) :
    ∃ frame i0 scE K a b cop mF, Scanned p W.mf l sb frame i0 scE ∧
      Pass Arch.x86 X.mabi X.prog (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime p W.mf frame
        i0 scE sb.back stt J K a b cop mF := by
  obtain ⟨frame, i0, scE, Sc⟩ := scanned_of hst
  obtain ⟨K, a, b, cop, mF, Ps⟩ := T.pass hf hst Sc.at_ Sc.run Sc.jmp Sc.back Sc.called
  exact ⟨frame, i0, scE, K, a, b, cop, mF, Sc, Ps⟩

/-- **A cold stub that does not collect, taken**: the pc moves to its `GrowStack`, the machine takes that row, and the
pc moves to the stub's `back`. -/
theorem grown (hst : mach_verify.segprod.stub_at p W.mf l = ok (some sb)) (still : Still W.mf)
    (collect : sb.collects = false) :
    sb.sp = opt_verify.seg.NONE ∧ ∃ K q q' tr, K + 1 < J ∧ stt K = movePc σt q ∧
      (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).calleeAt X.prog X.func q = some .grow ∧
      MachEv.RowSat Arch.x86 X.mabi X.prog runtime
        (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).signals
        ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row .grow) (movePc σt q) tr (stt (K + 1)) ∧
      σt' = movePc (stt (K + 1)) q' := by
  obtain ⟨frame, i0, scE, K, a, b, cop, mF, Sc, Ps⟩ := passed T hf hst
  obtain ⟨eK, fK⟩ := at_call T hf Ps
  obtain ⟨cal, tr, hcal, -, hg, sat⟩ := call_row T hf Ps
  obtain ⟨⟨n, rfl⟩, hsp⟩ : (∃ n, cop = .GrowStack n) ∧ scE.sp = opt_verify.seg.NONE := by
    rcases Ps.split.callAt with ⟨_, _, _, h⟩ | h
    · rw [Sc.collects, collect] at h
      cases h
    · exact h
  obtain rfl := hg.mpr ⟨n, rfl⟩
  have hla := labelsAgree_of T.lp T.below T.uniq
  have hnone := noLabelNone_of T.below
  obtain ⟨hmv, hsv⟩ := still _ _ _ _ n Ps.split.call Ps.split.op
  obtain ⟨-, q, e⟩ := pre_still Ps.pre rfl Ps.first.2 hmv hsv
  -- after the call nothing is restored
  have esv : scE.saves = a.saves :=
    (Ps.post.saves_eq Ps.split.after).trans (scan_saves_called Ps.split.call Ps.split.after)
  have hld : scE.loads.val = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
    have h := Sc.loads y hy
    rw [esv, hsv] at h
    cases h
  obtain ⟨q2, e2⟩ := post_still hla hnone Ps.post Ps.split.after Ps.resumed hld
  obtain ⟨k, -, eJ⟩ := Ps.after
  have eK' : stt K = movePc σt q := by
    rw [eK, e, Ps.first.1, T.start]
    rfl
  have fq : (stt K).m.pc = q := by rw [eK']; rfl
  refine ⟨Sc.sp.symm.trans hsp, K, q, k, tr, Ps.lt, eK', ?_, ?_, ?_⟩
  · rw [← fK, ← fq]
    exact hcal
  · rw [← eK']
    exact sat
  · rw [← T.last, eJ, e2]
    rfl

/-- **Back from a taken cold stub** the machine is in the same activation, SP and `ctx` kept (`tgtPc_event`'s
`stub`). -/
theorem taken_back (x86 : X.arch = Arch.x86) (hst : mach_verify.segprod.stub_at p W.mf l = ok (some sb)) (d : I64) :
    BackAtPc X σt σt' d σt'.m.pc := by
  obtain ⟨frame, i0, scE, K, a, b, cop, mF, Sc, Ps⟩ := passed T hf hst
  obtain ⟨eK, fK⟩ := at_call T hf Ps
  obtain ⟨cal, tr, -, hq, -, sat⟩ := call_row T hf Ps
  have next : ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row cal).resumes = .next := by
    rcases hq with rfl | rfl | rfl <;> rfl
  have R := regsAre_x86 T.regs
  obtain ⟨-, -, xc⟩ := BeamcProofs.CertCheck.SegprodGcSite.ri_x86 T.regs
  have cx : p.ri.ctx.val = Arch.x86.ctxReg := xc
  unfold MachEv.RowSat at sat
  obtain ⟨hres, -, -, -, -, -, -, -, -, hctx, -⟩ := sat
  rw [next] at hres
  obtain ⟨-, func, -, ent, sp⟩ := hres
  obtain ⟨k, -, eJ⟩ := Ps.after
  have spK : (stt K).m.regs Arch.x86.spReg = σt.m.regs Arch.x86.spReg := by
    rw [Ps.regs Arch.x86.spReg fun d hd e => (R.args d hd).1 (e.trans R.sp.symm), T.start]
    rfl
  have ctxK : (stt K).m.regs Arch.x86.ctxReg = σt.m.regs Arch.x86.ctxReg := by
    rw [Ps.regs Arch.x86.ctxReg fun d hd e => (args_x86 T.regs hd).2.1 e, T.start]
    rfl
  obtain ⟨ksp, kctx⟩ := Ps.kept
  rw [R.sp] at ksp
  rw [cx] at kctx
  have entK : (stt K).entered = σt.entered := by rw [eK]
  have ent' : (stt J).entered = σt.entered := by
    rw [eJ]
    exact ent.trans entK
  rw [← T.last]
  refine ⟨?_, rfl, ?_, ?_, fun e => ent'.trans e, fun _ e => .inl (ent'.trans e)⟩
  · rw [eJ]
    exact func.trans (fK.trans hf.symm)
  · rw [x86]
    exact ksp.trans (sp.trans spK)
  · rw [x86]
    exact kctx.trans (hctx.trans ctxK)

/-- **The callee-saved registers' homes across a taken cold stub**: at its call they hold what they held at the branch,
and after it what the call left. The save slots lie below the CSR save area. -/
theorem pass_homes {frame : I64} {i0 : Usize} {scE a b : mach_verify.segprod.StubScan} {K : Nat}
    {cop : beamc_core.mach.MachOp} {mF : MState} (Sc : Scanned p W.mf l sb frame i0 scE)
    (Ps : Pass Arch.x86 X.mabi X.prog (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime p W.mf
      frame i0 scE sb.back stt J K a b cop mF) (hst : mach_verify.segprod.stub_at p W.mf l = ok (some sb))
    {rr kept : alloc.vec.Vec opt_verify.seg.Loc} (split : mach_verify.segprod.stub_reg_split W.mf sb = ok (rr, kept))
    (slotsOk : mach_verify.segprod.stub_slots_ok W.mf sb = ok true)
    (hff : mach_verify.segprod.frame_fits W.mf = ok true)
    (mfIn : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog X.func W.mf) :
    ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 X.prog (stt K) r = homeCsr Arch.x86 X.prog σt r ∧
      homeCsr Arch.x86 X.prog σt' r = homeCsr Arch.x86 X.prog (stt (K + 1)) r := by
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbelow, hfit⟩ :=
    stub_prod_facts hst split slotsOk hff
  have hla := labelsAgree_of T.lp T.below T.uniq
  have hnone := noLabelNone_of T.below
  have R := regsAre_x86 T.regs
  obtain ⟨eK, fK⟩ := at_call T hf Ps
  obtain ⟨cal, tr, -, hq, -, sat⟩ := call_row T hf Ps
  have fK1 : (stt (K + 1)).func = X.func := by
    have next : ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row cal).resumes = .next := by
      rcases hq with rfl | rfl | rfl <;> rfl
    unfold MachEv.RowSat at sat
    have hres := sat.1
    rw [next] at hres
    exact hres.2.1.trans fK
  have csrs3 : ∀ r : Nat, r ∈ Arch.x86.csrs → r = 3 ∨ r = 5 ∨ r = 12 := by
    intro r hr
    simpa [Arch.x86] using hr
  have hsv : X.prog.saved Arch.x86 X.func = MachEv.savedCsrs [3, 5, 12] W.mf.saved_csr_mask.val := by
    unfold MachEv.Prog.saved
    rw [mfIn.mask]
    rfl
  have hfr : W.mf.frame_size.val < 2 ^ 32 := W.mf.frame_size.hBounds
  have hnn := scan_saves_nonneg Sc.run rfl
  have hnc := scan_saves_noncsr Sc.run rfl
  have hb : ∀ x ∈ scE.saves.val, x.2.val + 8 ≤
      (X.prog.frameSize X.func : Int) - 8 * (X.prog.saved Arch.x86 X.func).length := by
    intro x hx
    have := hbelow x.2 (by rw [Sc.slots]; exact List.mem_map_of_mem hx)
    rw [cast_i64_val'] at this
    rw [hsv, mfIn.frame]
    exact this
  have esv : scE.saves = a.saves :=
    (Ps.post.saves_eq Ps.split.after).trans (scan_saves_called Ps.split.call Ps.split.after)
  -- before the call
  obtain ⟨I1, -⟩ := pre_run (argsApart_x86 T.regs) Sc.apart Ps.pre (by rw [esv])
    (PreInv.start p.ri.sp.val p.ri.ctx.val (stt 1).m) Ps.first.2
  have m1 : (stt 1).m = (movePc σt pl).m.adv := by rw [Ps.first.1, T.start]
  -- after it
  obtain ⟨ld, -, hregs⟩ := Ps.pre.facts rfl (by simp [scan0])
  have lb : b.loads.val = [] := by
    rw [scan_loads_uncalled Ps.split.call Ps.split.before, ld]
    rfl
  obtain ⟨I2, -⟩ := post_run hla hnone (loads_uniq Sc.apart Sc.loads)
    (fun x hx => hregs x (by rw [← esv]; exact Sc.loads x hx)) Ps.post (List.prefix_refl _)
    (by rw [lb]; exact PostInv.start p.ri.sp.val p.ri.ctx.val (stt (K + 1)).m) Ps.split.after Ps.resumed
  obtain ⟨k, -, eJ⟩ := Ps.after
  rw [T.last] at eJ
  intro r hr
  have h3 := csrs3 r hr
  constructor
  · rw [eK]
    refine homeCsr_stub (saves := scE.saves.val) ?_ ?_ (fun ad h => ?_) hnn (by rw [hf, mfIn.frame]; exact hfr)
      (by rw [hf, hsv, mfIn.frame]; exact hfit) (by rw [hf]; exact hb)
    · have h := I1.sp
      rw [R.sp, m1] at h
      exact h
    · rw [Ps.regs r fun d hd e => by obtain ⟨-, -, d3, d5, d12⟩ := args_x86 T.regs hd; omega, T.start]
      rfl
    · have h' := I1.other ad (fun x hx => by
        rw [R.sp, m1]
        exact h x (by rw [esv]; exact hx))
      rw [m1] at h'
      exact h'
  · rw [eJ]
    refine homeCsr_stub (saves := scE.saves.val) ?_ ?_ (fun ad _ => ?_) hnn (by rw [fK1, mfIn.frame]; exact hfr)
      (by rw [fK1, hsv, mfIn.frame]; exact hfit) (by rw [fK1]; exact hb)
    · have h := I2.sp
      rw [R.sp] at h
      exact h
    · exact I2.unloaded r fun x hx e => by
        have := hnc x (Sc.loads x hx)
        omega
    · show mF.mem.read64 ad = _
      rw [I2.mem]

end Taken

end BeamcProofs.RouteB.Checker.StubStill
