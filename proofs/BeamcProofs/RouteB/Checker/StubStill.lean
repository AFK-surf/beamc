import BeamcProofs.RouteB.Checker.GcStubSite

/-!
# What a pass through a cold stub leaves in place (GC-TGT, LV; x86-64)

`GcStubSite.site_grow` and the pending callers' half of the entry words ask of the machine's pass through a taken cold
stub (`StubPass.Pass`):

* `grown`: a stub that does not collect calls `GrowStack`; its ops before the call and after it move the pc alone
  (`Still`: a growth comes after nothing but labels; the producer's scan, #2272);
* `taken_back`: the machine is back in the function, SP and `ctx` kept (`OpenTgt.BackAtPc`);
* `pass_homes`: the words at the callee-saved registers' homes are the branch's where the call is made, and after the
  stub the ones the call left;
* `alloc_room`: a stub that asks `GcAlloc` for words leaves them free above the heap register (E2-ROOM).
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

/-- After the call a scan keeps what it read of the words asked for. -/
theorem words_called {x y : mach_verify.segprod.StubScan} (h : Relation.ReflTransGen (ScanStep p mf frame) x y)
    (hx : x.called = true) : y.has_words = x.has_words ∧ y.words = x.words ∧ y.gc_alloc = x.gc_alloc := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @tail b c hb hs ih =>
    have hc := (scan_sp_called hb hx).1
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨-, op, -, hso⟩ := hs
    cases op with
    | Label x =>
      obtain ⟨-, keep, -⟩ := hso
      exact ⟨keep.has_words.trans i1, keep.words.trans i2, keep.gc_alloc.trans i3⟩
    | Load d base off =>
      obtain ⟨-, -, -, -, -, g, -, w1, w2, -⟩ := hso
      exact ⟨w1.trans i1, w2.trans i2, g.trans i3⟩
    | Jmp l =>
      obtain ⟨-, -, -, g, -, w1, w2, -⟩ := hso
      exact ⟨w1.trans i1, w2.trans i2, g.trans i3⟩
    | MovRR d s => exact absurd (hc.symm.trans hso.1) (by simp)
    | MovRI d imm => exact absurd (hc.symm.trans hso.1) (by simp)
    | Store src base off => exact absurd (hc.symm.trans hso.1) (by simp)
    | CallRt sym k => exact absurd (hc.symm.trans hso.1) (by simp)
    | GrowStack n => exact absurd (hc.symm.trans hso.1) (by simp)
    | _ => exact hso.elim

/-- The saves of an accepted scan are not the heap register. -/
theorem scan_saves_noheap {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (h0 : sc0.saves.val = []) :
    ∀ x ∈ sc.saves.val, x.1.val ≠ p.ri.heap.val := by
  induction h with
  | refl => rw [h0]; simp
  | @tail a b _ hs ih =>
    obtain ⟨-, op, -, hso⟩ := hs
    cases op with
    | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Store src base off =>
      obtain ⟨-, -, -, -, hsv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := hso
      rw [hsv]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.mp hx]
        simp only [cast_u8_u32]
        exact fun e => hh (UScalar.eq_of_val_eq e)
    | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | _ => exact hso.elim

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
  alloc : sb.alloc_words = (if scE.gc_alloc then (if scE.has_words then some scE.words else none) else none)

theorem scanned_of {l : U32} {sb : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_at p mf l = ok (some sb)) : ∃ frame i0 scE, Scanned p mf l sb frame i0 scE := by
  obtain ⟨pos0, hpos, hnp, frame, hf0, hf1, i0, sc, hi0, hrun, -, hback, hbne, hsp, hcol, hal, hreg, -, -, hls, hfin,
    hslots⟩ := stub_at_spec h
  obtain ⟨a, b, scE, h1, h2, h3, h4, h5, hbE, hE, h6⟩ :=
    BeamcProofs.CertCheck.SegprodGcStubTrack.scan_split hrun hback hbne
  obtain ⟨c5, -, -⟩ := scan_sp_called h5 h4
  obtain ⟨-, s6, k6⟩ := scan_sp_called h6 c5
  have es : sc.saves = scE.saves := saves_called h6 c5
  obtain ⟨w1, w2, w3⟩ := words_called h6 c5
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
      slots := by rw [← es]; exact hslots
      alloc := by rw [← w1, ← w2, ← w3]; exact hal }⟩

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

/-- **A register move into the second argument register clears the words read** (`segprod.rs` `stub_scan_op`,
#2272): the words a stub asks for are its last write there. -/
def WordsKept (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  ∀ (p : mach_verify.segprod.Prod) (frame : I64) (a b : mach_verify.segprod.StubScan) (d s : U8),
    ScanStep p mf frame a b → mf.ops.val[a.i.val]? = some (.MovRR d s) → p.ri.args.val[1]? = some d →
      b.has_words = false

/-- **At the call the second argument register holds the words read.** -/
theorem pre_words (wk : WordsKept mf) {r : U8} (hr : p.ri.args.val[1]? = some r)
    {a b : mach_verify.segprod.StubScan} {m m' : MState} (h : PreRun p mf frame a m b m') :
    a.called = false → m.pc = a.i.val → (a.has_words = true → m.regs r.val = a.words.bv) →
      (b.has_words = true → m'.regs r.val = b.words.bv) ∧ b.gc_alloc = a.gc_alloc := by
  induction h with
  | @refl sc m => exact fun _ _ h => ⟨h, rfl⟩
  | @step sc sc1 sc2 m m1 m2 hs hc hst _ ih =>
    intro h0 hp hw
    have p1 : m1.pc = sc1.i.val := preRun_pc (.step hs hc hst .refl) hp
    have go : (sc1.has_words = true → m1.regs r.val = sc1.words.bv) → sc1.gc_alloc = sc.gc_alloc →
        (sc2.has_words = true → m2.regs r.val = sc2.words.bv) ∧ sc2.gc_alloc = sc.gc_alloc := fun h1 h2 =>
      ⟨(ih hc p1 h1).1, (ih hc p1 h1).2.trans h2⟩
    obtain ⟨op, hop, hso⟩ := hs.2
    have hop' : mf.ops.val[m.pc]? = some op := by rw [hp]; exact hop
    cases op with
    | Label x =>
      obtain ⟨-, keep, -⟩ := hso
      refine go (fun h => ?_) keep.gc_alloc
      rw [step_label hop' hst, keep.words]
      exact hw (keep.has_words.symm.trans h)
    | MovRR d s =>
      obtain ⟨-, -, keep, -⟩ := hso
      refine go (fun h => ?_) keep.gc_alloc
      have hd : r.val ≠ d.val := by
        intro e
        have e : r = d := UScalar.eq_of_val_eq e
        rw [wk p frame sc sc1 d s hs hop (e ▸ hr)] at h
        cases h
      rw [step_movRR hop' hst, keep.words]
      show Function.update m.regs d.val _ r.val = _
      rw [Function.update_of_ne hd]
      obtain ⟨a1, ha1, -, same⟩ := keep.has_words
      obtain rfl := Option.some.inj (hr.symm.trans ha1)
      exact hw ((same fun e => hd (congrArg UScalar.val e.symm)).symm.trans h)
    | MovRI d imm =>
      obtain ⟨-, -, ⟨a1, ha1, h1, h2⟩, -, -, g, -⟩ := hso
      obtain rfl := Option.some.inj (hr.symm.trans ha1)
      refine go (fun h => ?_) g
      rw [step_movRI hop' hst]
      show Function.update m.regs d.val imm.bv r.val = _
      by_cases e : d = r
      · rw [(h1 e).2, e, Function.update_self]
      · rw [Function.update_of_ne fun h => e (UScalar.eq_of_val_eq h.symm), (h2 e).2]
        exact hw ((h2 e).1.symm.trans h)
    | Store src base off =>
      obtain ⟨-, -, -, -, -, -, -, g, -, w1, w2, -⟩ := hso
      refine go (fun h => ?_) g
      rw [step_store hop' hst, w2]
      exact hw (w1.symm.trans h)
    | Load dst base off => exact absurd (h0.symm.trans hso.1) (by simp)
    | Jmp x => exact absurd (h0.symm.trans hso.1) (by simp)
    | CallRt sym k => exact absurd (hc.symm.trans hso.2.2.1) (by simp)
    | GrowStack n => exact absurd (hc.symm.trans hso.2.1) (by simp)
    | _ => exact hso.elim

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
    · exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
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

/-- **From the call on** a stub's ops keep the memory, and every register it does not restore. -/
theorem post_inv {frame : I64} {i0 : Usize} {scE a b : mach_verify.segprod.StubScan} {K : Nat}
    {cop : beamc_core.mach.MachOp} {mF : MState} (Sc : Scanned p W.mf l sb frame i0 scE)
    (Ps : Pass Arch.x86 X.mabi X.prog (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime p W.mf
      frame i0 scE sb.back stt J K a b cop mF) :
    PostInv p.ri.sp.val p.ri.ctx.val (stt (K + 1)).m mF scE.loads.val := by
  have esv : scE.saves = a.saves :=
    (Ps.post.saves_eq Ps.split.after).trans (scan_saves_called Ps.split.call Ps.split.after)
  obtain ⟨ld, -, hregs⟩ := Ps.pre.facts rfl (by simp [scan0])
  have lb : b.loads.val = [] := by
    rw [scan_loads_uncalled Ps.split.call Ps.split.before, ld]
    rfl
  exact (post_run (labelsAgree_of T.lp T.below T.uniq) (noLabelNone_of T.below) (loads_uniq Sc.apart Sc.loads)
    (fun x hx => hregs x (by rw [← esv]; exact Sc.loads x hx)) Ps.post (List.prefix_refl _)
    (by rw [lb]; exact PostInv.start p.ri.sp.val p.ri.ctx.val (stt (K + 1)).m) Ps.split.after Ps.resumed).1

/-- **A stub that asks for `w` words, taken, leaves them free above the heap register** (E2-ROOM, R-RT-GcAlloc): its
call is `GcAlloc`, its second argument `w`, and its restores leave the heap register. -/
theorem alloc_room (hst : mach_verify.segprod.stub_at p W.mf l = ok (some sb)) (wk : WordsKept W.mf)
    (args : p.ri.args.val.map (·.val) = Arch.x86.cArgs) {w : U64} (hw : sb.alloc_words = some w) :
    (σt'.m.regs Arch.x86.heapReg).toNat + 8 * w.val ≤ (MachEv.ctxWord X.mabi σt' .heapLimit).toNat := by
  obtain ⟨frame, i0, scE, K, a, b, cop, mF, Sc, Ps⟩ := passed T hf hst
  have R := regsAre_x86 T.regs
  -- what the scan read
  have hal := Sc.alloc
  rw [hw] at hal
  obtain ⟨w1, w2, w3⟩ := words_called Ps.split.rest Ps.split.after
  have hg : scE.gc_alloc = true := by
    by_contra h
    rw [if_neg h] at hal
    cases hal
  rw [if_pos hg] at hal
  have hh : scE.has_words = true := by
    by_contra h
    rw [if_neg h] at hal
    cases hal
  rw [if_pos hh] at hal
  obtain rfl := Option.some.inj hal
  -- the second argument register
  have len : 1 < p.ri.args.val.length := by
    have h := congrArg List.length args
    rw [List.length_map] at h
    rw [h]
    decide
  have hr : p.ri.args.val[1]? = some p.ri.args.val[1] := List.getElem?_eq_getElem len
  have hr6 : (p.ri.args.val[1]).val = 6 := by
    have h := congrArg (fun q : List Nat => q[1]?) args
    simpa [hr, Arch.x86] using h
  obtain ⟨pw, pg⟩ := pre_words wk hr Ps.pre rfl Ps.first.2 (fun h => by simp [scan0] at h)
  -- its call is `GcAlloc`
  obtain ⟨-, fK⟩ := at_call T hf Ps
  have hop : X.prog.opAt (stt K).func (stt K).m.pc = some cop := by
    have h := Ps.split.op
    rw [← Ps.atCall] at h
    rw [fK]
    simp [MachEv.Prog.opAt, T.ops, h]
  obtain ⟨cal, tr, hcal, -, -, sat⟩ := call_row T hf Ps
  obtain ⟨op, hopa, hso⟩ := Ps.split.call.2
  obtain rfl := Option.some.inj (hopa.symm.trans Ps.split.op)
  have hb : b.gc_alloc = true := w3.symm.trans hg
  have key : cal = .rt .GcAlloc ∧ a.has_words = b.has_words ∧ a.words = b.words := by
    rcases Ps.split.callAt with ⟨sym, rfl, hs, -⟩ | ⟨⟨n, rfl⟩, -⟩
    · obtain ⟨-, -, -, eg, -, -, -, h1, h2, -⟩ := hso
      refine ⟨?_, h1.symm, h2.symm⟩
      simp only [MachEv.AbiTable.calleeAt, hop, Option.some.injEq] at hcal
      rw [← hcal]
      rcases hs with rfl | rfl
      · rw [hb] at eg
        revert eg
        simp (config := {decide := true}) [mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq, read_discriminant,
          beamc_core.mach.RtSym.read_discriminant] <;> decide
      · rfl
    · obtain ⟨-, -, -, -, eg, -⟩ := hso
      rw [eg, pg] at hb
      exact absurd hb (by simp [scan0])
  obtain ⟨rfl, k1, k2⟩ := key
  have arg : Arch.x86.arg (stt K).m 1 = scE.words.bv := by
    show (stt K).m.regs 6 = _
    rw [← hr6, pw (k1.trans (w1.symm.trans hh)), k2, w2]
  -- the row
  unfold MachEv.RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hold, -⟩ := sat
  have hold : MachEv.RowSem.holds Arch.x86 X.mabi X.prog runtime .gcAlloc (stt K) tr w₁ (stt (K + 1)) := hold
  obtain ⟨-, -, room⟩ := hold
  rw [arg] at room
  -- after it
  have I2 := post_inv T hf Sc Ps
  obtain ⟨k, -, eJ⟩ := Ps.after
  rw [T.last] at eJ
  have e1 : σt'.m.regs Arch.x86.heapReg = (stt (K + 1)).m.regs Arch.x86.heapReg := by
    rw [eJ]
    exact I2.unloaded _ fun x hx e =>
      scan_saves_noheap Sc.run rfl x (Sc.loads x hx) (e.trans R.heap.symm)
  have e2 : MachEv.ctxWord X.mabi σt' .heapLimit = MachEv.ctxWord X.mabi (stt (K + 1)) .heapLimit := by
    rw [eJ]
    show mF.mem.read64 _ = _
    rw [I2.mem]
    rfl
  rw [e1, e2]
  exact room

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
  have I2 := post_inv T hf Sc Ps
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
