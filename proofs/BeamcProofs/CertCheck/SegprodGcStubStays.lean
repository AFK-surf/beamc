import BeamcProofs.CertCheck.SegprodGcStubRun
import BeamcProofs.Sim.FullReprFacts

/-!
# Inside a cold stub the source stays (`AheadStay.kept_stub`'s premise `stub`; G7)

Between a `Jcc` to a cold stub and the stub's `back` label each step of the machine is either the stub's
runtime call (a yield, an allocation or a stack growth) or an op that leaves the frames, the outcome and
the process as they are and loses nothing of the heap view (`stub_stays`):

* before the call (`stub_phases`, positions below `K`) `sp` and the heap register are the branch's, no
  argument register being either, so a save goes to this frame, apart from the young generation at the
  branch (`fit`) and therefore still (`heapView_write_outside`);
* after it a restore is into no heap register: every restore is a save (`stub_at`) and no save is of the
  heap register (`stub_scan_op`'s `Store`).
-/

namespace BeamcProofs.CertCheck.SegprodGcStubStays

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach
open BeamcProofs.CertCheck.SegprodGcStubTrack
open BeamcProofs.CertCheck.SegprodGcStubRun

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {frame : Std.I64}

/-! ## The scan: no restore of the heap register -/

/-- Along a scan, no save is of the heap register. -/
theorem scan_saves_heap {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) x y)
    (hx : ∀ s ∈ x.saves.val, s.1.val ≠ p.ri.heap.val) : ∀ s ∈ y.saves.val, s.1.val ≠ p.ri.heap.val := by
  induction h with
  | refl => exact hx
  | tail _ hs ih =>
    obtain ⟨-, op, -, hso⟩ := hs
    cases op with
    | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Store src base off =>
      obtain ⟨-, -, -, -, hsv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := hso
      rw [hsv]
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ih s hs
      · rw [List.mem_singleton.mp hs]
        simp only [cast_u8_u32]
        exact fun e => hh (UScalar.eq_of_val_eq e)
    | Load d b o => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | CallRt sym sp => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Jmp l => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | _ => exact hso.elim

/-- An op that restores no heap register. -/
def KeepsHeap (p : mach_verify.segprod.Prod) (op : beamc_core.mach.MachOp) : Prop :=
  ∀ d b o, op = .Load d b o → d.val ≠ p.ri.heap.val

/-- A scan step's op, when the restores so far are of no heap register. -/
theorem keepsHeap_of_scan {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y)
    (h : ∀ s ∈ y.loads.val, s.1.val ≠ p.ri.heap.val) {op : beamc_core.mach.MachOp}
    (hop : mf.ops.val[x.i.val]? = some op) : KeepsHeap p op := by
  rintro d b o rfl
  obtain ⟨-, op', hop', hso⟩ := hs
  rw [hop] at hop'
  cases Option.some.inj hop'
  obtain ⟨-, -, hld, -⟩ := hso
  have := h (UScalar.cast .U32 d, o) (by rw [hld]; simp)
  simpa only [cast_u8_u32] using this

/-- A scan step at a store saves. -/
theorem scan_store_saves {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y) {r b : Std.U8}
    {o : Std.I32} (hop : mf.ops.val[x.i.val]? = some (.Store r b o)) : y.saves.val ≠ [] := by
  obtain ⟨-, op', hop', hso⟩ := hs
  rw [hop] at hop'
  cases Option.some.inj hop'
  obtain ⟨-, -, -, -, hsv, -⟩ := hso
  rw [hsv]
  simp

/-! ## The stub's two phases -/

/-- `pre_track`, with the scan's step at every position before the call. -/
theorem pre_track_lt {sc a : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (PreScan p mf frame) sc a) :
    ∃ n, ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val → Local mf.ops.val st J →
      (∀ j, j ≤ J → j < n → ∃ sc' x, PreScan p mf frame sc' x ∧
          Relation.ReflTransGen (PreScan p mf frame) x a ∧ PreRun p mf frame sc (st 0) sc' (st j)) ∧
        (n ≤ J → PreRun p mf frame sc (st 0) a (st n)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, fun st J _ _ => ⟨fun j _ hj => absurd hj (Nat.not_lt_zero j), fun _ => .refl⟩⟩
  | @head sc sc1 hs hrest ih =>
    obtain ⟨n, H⟩ := ih
    refine ⟨n + 1, fun st J hpc hl => ?_⟩
    cases J with
    | zero =>
      refine ⟨fun j hj _ => ⟨sc, sc1, hs, hrest, ?_⟩, fun h => absurd h (by omega)⟩
      obtain rfl : j = 0 := by omega
      exact .refl
    | succ J =>
      obtain ⟨hscan, hc⟩ := hs
      have hstep : MachStep mf.ops.val (st 0) (st 1) := by
        obtain ⟨-, op, hop, hso⟩ := id hscan
        refine hl 0 (by omega) op (by rw [hpc]; exact hop) ?_
        rintro (⟨sym, sp, rfl⟩ | ⟨fr, rfl⟩)
        · obtain ⟨-, -, hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
        · obtain ⟨-, hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
      have hpc1 : (st 1).pc = sc1.i.val :=
        (pre_step_reg (r := 256) (fun d _ e => by
          have := d.hBounds
          simp only [UScalarTy.numBits] at this
          omega) hscan hc hpc hstep).2
      obtain ⟨h1, h2⟩ := H (fun i => st (i + 1)) J hpc1 (hl.shift 1)
      refine ⟨fun j hj hjn => ?_, fun hn => .step hscan hc hstep (h2 (by omega))⟩
      cases j with
      | zero => exact ⟨sc, sc1, ⟨hscan, hc⟩, hrest, .refl⟩
      | succ j =>
        obtain ⟨sc', x, hx, hxa, hp⟩ := h1 j (by omega) (by omega)
        exact ⟨sc', x, hx, hxa, .step hscan hc hstep hp⟩

/-- **From the stub's label, position by position**: below `K` the stub's saves (none, if the stub has no save
slot) and argument moves, every register that is no argument register as at the label; at `K` its runtime call; from there to `N` its
restores, none of the heap register; at `N` the label it jumps back to. -/
theorem stub_phases (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) :
    ∃ K N frame, FrameIs p frame ∧ ∀ (st : Nat → MState) (J : Nat),
      mf.ops.val[(st 0).pc]? = some (.Label l) → Local mf.ops.val st J → Resumes mf.ops.val st J →
      (∀ j, j ≤ J → j < K → ∃ op, mf.ops.val[(st j).pc]? = some op ∧ PreOp p frame op ∧
        ((∃ r b o, op = .Store r b o) → stub.slots.val ≠ []) ∧
        ∀ r : Nat, (∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r) →
          (st j).regs r = (st 0).regs r) ∧
      (K ≤ J → ∃ sp c op, mf.ops.val[(st K).pc]? = some op ∧ CallAt sp c op) ∧
      (∀ j, j ≤ J → K < j → j < N → ∃ op, mf.ops.val[(st j).pc]? = some op ∧ PostOp p op ∧
        KeepsHeap p op) ∧
      (N ≤ J → mf.ops.val[(st N).pc]? = some (.Label stub.back)) := by
  obtain ⟨pos0, hpos, hnp, frame, hf0, hf1, i0, sc, hi0, hrun, -, hback, hbn, -, -, -, -, -, -, hls, -, hslots⟩ :=
    stub_at_spec hst
  obtain ⟨a, b, scE, hpre, hab, ha, hb, hrest, hE, hjmp, hEsc⟩ := scan_split hrun hback hbn
  have hreg : ∀ s ∈ scE.loads.val, s.1.val ≠ p.ri.sp.val ∧ s.1.val ≠ p.ri.ctx.val := fun s hs =>
    scanStep_saves_regs hrun (fun _ h => absurd h (by simp [scan0, alloc.vec.Vec.new])) s
      (hls s ((scanStep_loads hEsc).subset hs))
  have hheap : ∀ s ∈ scE.loads.val, s.1.val ≠ p.ri.heap.val := fun s hs =>
    scan_saves_heap hrun (fun _ h => absurd h (by simp [scan0, alloc.vec.Vec.new])) s
      (hls s ((scanStep_loads hEsc).subset hs))
  obtain ⟨n1, H1⟩ := pre_track_lt hpre
  obtain ⟨n2, H2⟩ := post_track hla hnone hrest hE hb
  have hi0v : i0.val = pos0.val + 1 := by
    have := UScalar.add_equiv pos0 1#usize; rw [hi0] at this; simp at this; omega
  have hlab : mach_verify.segprod.label_at p l = ok pos0 := label_at_of_get hpos
  have ncL : ∀ x, ¬ CallOp (.Label x) := by rintro x (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
  have ncJ : ∀ x, ¬ CallOp (.Jmp x) := by rintro x (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
  obtain ⟨cop, hcop, hcall⟩ := callAt_of_scan hab ha hb
  have hcC : CallOp cop := by
    rcases hcall with ⟨sym, rfl, -⟩ | ⟨⟨fr, rfl⟩, -⟩
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hbi : b.i.val = a.i.val + 1 := callAt_next hab ha hb
  refine ⟨n1 + 1, n1 + n2 + 3, frame, ⟨hf0, hf1⟩, fun st J h0 hl hres => ?_⟩
  have hk0 := hla l pos0 (st 0).pc hlab hnp h0
  have e1 : 1 ≤ J → st 1 = (st 0).adv := fun hJ => step_label h0 (hl 0 (by omega) _ h0 (ncL l))
  have p1 : 1 ≤ J → (st 1).pc = i0.val := by
    intro hJ
    rw [e1 hJ]
    simp [MState.adv, hk0, hi0v]
  have T1 := fun hJ : 1 ≤ J => H1 (fun i => st (i + 1)) (J - 1) (p1 hJ) (hl.shift 1)
  have pcall : n1 + 1 ≤ J → (st (n1 + 1)).pc = a.i.val := by
    intro hJ
    have h := (T1 (by omega)).2 (by omega)
    exact preRun_pc h (p1 (by omega))
  have p2 : n1 + 2 ≤ J → (st (n1 + 2)).pc = b.i.val := by
    intro hJ
    have h1 := pcall (by omega)
    have h2 := hres (n1 + 1) (by omega) cop (by rw [h1]; exact hcop) hcC
    rw [show n1 + 1 + 1 = n1 + 2 by omega] at h2
    rw [h2, h1, hbi]
  have T2 := fun hJ : n1 + 2 ≤ J =>
    H2 (fun i => st (i + (n1 + 2))) (J - (n1 + 2))
      (by show (st (0 + (n1 + 2))).pc = _; rw [Nat.zero_add]; exact p2 hJ) (hl.shift (n1 + 2))
  refine ⟨fun j hj hjK => ?_, fun hK => ⟨_, _, cop, by rw [pcall hK]; exact hcop, hcall⟩,
    fun j hj hjK hjN => ?_, fun hN => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨_, h0, .inl ⟨l, rfl⟩, (fun ⟨_, _, _, e⟩ => nomatch e), fun _ _ => rfl⟩
    obtain ⟨sc', x, hx, hxa, hp⟩ := (T1 (by omega)).1 (j - 1) (by omega) (by omega)
    have ej : j - 1 + 1 = j := by omega
    have hpc : (st j).pc = sc'.i.val := by
      have e : (st (j - 1 + 1)).pc = sc'.i.val := preRun_pc hp (p1 (by omega))
      rwa [ej] at e
    obtain ⟨op, h3, h4⟩ := preOp_of_scan hx.1 (preRun_called hp rfl) hx.2
    refine ⟨op, by rw [hpc]; exact h3, h4, ?_, fun r hr => ?_⟩
    · -- a save is one of the stub's
      rintro ⟨r, b', o, rfl⟩
      have hsub := scanStep_saves (((preScan_scan hxa).trans (.head hab hrest)).trans hEsc)
      have hne := scan_store_saves hx.1 h3
      rw [hslots]
      intro e
      rw [List.map_eq_nil_iff] at e
      rw [e] at hsub
      exact hne (List.prefix_nil.mp hsub)
    have e : (st (j - 1 + 1)).regs r = (st (0 + 1)).regs r := pre_run_reg hr hp (p1 (by omega))
    rw [ej, Nat.zero_add, e1 (by omega)] at e
    exact e
  · obtain ⟨sc', m, hr, hp, hm⟩ := (T2 (by omega)).1 (j - (n1 + 2)) (by omega) (by omega)
    replace hm : st j = m ∨ ∃ k l, st j = m.goto k ∧ mf.ops.val[k]? = some (.Label l) ∧
        HopAt p mf frame scE k l := by
      have := hm
      rwa [show j - (n1 + 2) + (n1 + 2) = j by omega] at this
    have b0 : (st (0 + (n1 + 2))).pc = b.i.val := by rw [Nat.zero_add]; exact p2 (by omega)
    have hpcm := postRun_pc hla hnone hp hb b0
    rcases hm with e | ⟨k, x, e, hk, -⟩
    · rw [e, hpcm]
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx⟩
      · exact ⟨_, hjmp, .inr (.inr ⟨_, rfl⟩), nofun⟩
      · have sub := (scanStep_loads hx.2).subset
        obtain ⟨op, h3, h4⟩ := postOp_of_scan hx.1 (postRun_called hp hb) fun s hs => hreg s (sub hs)
        exact ⟨op, h3, h4, keepsHeap_of_scan hx.1 (fun s hs => hheap s (sub hs)) h3⟩
    · rw [e]; exact ⟨_, hk, .inl ⟨x, rfl⟩, nofun⟩
  · have h := (T2 (by omega)).2 (by omega)
    have b0 : (st (0 + (n1 + 2))).pc = b.i.val := by rw [Nat.zero_add]; exact p2 (by omega)
    have hpc : (st (n2 + (n1 + 2))).pc = scE.i.val := postRun_pc hla hnone h hb b0
    rw [show n2 + (n1 + 2) = n1 + n2 + 2 by omega] at hpc
    have hj : mf.ops.val[(st (n1 + n2 + 2)).pc]? = some (.Jmp stub.back) := by rw [hpc]; exact hjmp
    obtain ⟨k, hk, e⟩ := step_jmp hj (hl (n1 + n2 + 2) (by omega) _ hj (ncJ _))
    rw [show n1 + n2 + 3 = n1 + n2 + 2 + 1 by omega, e]
    simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk

/-! ## The machine's steps -/

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W} {thunkOf : Nat → Option ThunkKind}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- An op of a cold stub that is not its call is a local op. -/
theorem stub_local {s s' : State W} {tr : Trace} {tbl : AbiTable W} {ops : List beamc_core.mach.MachOp}
    {f : Nat} {op : beamc_core.mach.MachOp} (hops : prog.funcs[f]? = some ops) (hf : s.func = f)
    (hop : ops[s.m.pc]? = some op) (h : (∃ frame, PreOp p frame op) ∨ PostOp p op)
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    tbl.calleeAt prog s.func s.m.pc = none ∧ ∃ m', s' = { s with m := m' } ∧ MachStep ops s.m m' := by
  have hat : prog.opAt s.func s.m.pc = some op := (opAt_of hops hf).trans hop
  have hc : tbl.calleeAt prog s.func s.m.pc = none := by
    unfold AbiTable.calleeAt
    rw [hat]
    rcases h with ⟨_, h⟩ | h
    · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> rfl
    · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;> rfl
  refine ⟨hc, ?_⟩
  cases e with
  | @localOp ops' m' _ hops' hm _ =>
    rw [hf, hops] at hops'
    cases hops'
    exact ⟨m', rfl, hm⟩
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | _ =>
    exfalso
    rcases h with ⟨_, h⟩ | h
    · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp_all
    · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;> simp_all

/-- A step to a cold stub's branch, taken or not, moves the pc only. -/
theorem jcc_keeps {s s' : State W} {tr : Trace} {tbl : AbiTable W} {ops : List beamc_core.mach.MachOp}
    {f : Nat} {c : beamc_core.mach.Cond} {l : Std.U32} (hops : prog.funcs[f]? = some ops)
    (hf : s.func = f) (hop : ops[s.m.pc]? = some (.Jcc c l))
    (e : MachEvStep arch abi prog tbl runtime s tr s') : s'.m.regs = s.m.regs ∧ s'.proc = s.proc := by
  have hat : prog.opAt s.func s.m.pc = some (.Jcc c l) := (opAt_of hops hf).trans hop
  cases e with
  | localOp _ hops' h _ =>
    rw [hf, hops] at hops'
    cases hops'
    refine ⟨?_, rfl⟩
    cases h <;> simp_all [MState.goto, MState.adv]
  | rtCall _ hc => simp [AbiTable.calleeAt, hat] at hc
  | _ => simp_all

/-- A step that stays: the stub's own call, or an op that keeps the frames, the outcome and the view. -/
def Stays (arch : MachEv.Arch) (prog : MachEv.Prog) (tbl : AbiTable W) (s s' : State W) : Prop :=
  (tbl.calleeAt prog s.func s.m.pc = none ∧ s'.frames = s.frames ∧ s'.outcome = s.outcome ∧
      (heapView arch prog s).Le (heapView arch prog s')) ∨
    ∃ c, tbl.calleeAt prog s.func s.m.pc = some c ∧ StubCallee c

theorem le_of_eq_view {h h' : HeapView} (e : h' = h) : h.Le h' := e ▸ HeapView.Le.refl h

/-- One step at an op after the call. -/
theorem post_stays {s s' : State W} {tr : Trace} {tbl : AbiTable W} {ops : List beamc_core.mach.MachOp}
    {f : Nat} {op : beamc_core.mach.MachOp} (hops : prog.funcs[f]? = some ops) (hf : s.func = f)
    (hpR : p.ri.heap.val = arch.heapReg) (hop : ops[s.m.pc]? = some op) (h : PostOp p op)
    (hk : KeepsHeap p op) (e : MachEvStep arch abi prog tbl runtime s tr s') :
    Stays arch prog tbl s s' := by
  obtain ⟨hc, m', rfl, hm⟩ := stub_local hops hf hop (.inr h) e
  refine .inl ⟨hc, rfl, rfl, le_of_eq_view ?_⟩
  rcases h with ⟨_, rfl⟩ | ⟨d, o, rfl, -⟩ | ⟨_, rfl⟩
  · rw [step_label hop hm]; exact heapView_congr rfl rfl rfl
  · rw [step_load hop hm]
    refine heapView_congr rfl rfl ?_
    have hne : arch.heapReg ≠ d.val := fun e => hk _ _ _ rfl (e.symm.trans hpR.symm)
    simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne hne]
  · obtain ⟨k, -, e⟩ := step_jmp hop hm
    rw [e]; exact heapView_congr rfl rfl rfl

/-- One step at an op before the call: `sp` is no argument register's, and at a save the frame is apart from
the young generation. -/
theorem pre_stays {s s' : State W} {tr : Trace} {tbl : AbiTable W} {ops : List beamc_core.mach.MachOp}
    {f : Nat} {op : beamc_core.mach.MachOp} (hops : prog.funcs[f]? = some ops) (hf : s.func = f)
    (hpR : p.ri.heap.val = arch.heapReg)
    (hargs : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ p.ri.heap.val)
    (hop : ops[s.m.pc]? = some op) (h : PreOp p frame op)
    (noWrap : (∃ r b o, op = .Store r b o) → (s.m.regs p.ri.sp.val).toNat + frame.val ≤ 2 ^ 64)
    (apart : (∃ r b o, op = .Store r b o) →
      (s.m.regs p.ri.sp.val).toNat + frame.val ≤ s.proc.youngLo.toNat ∨
        (s.m.regs arch.heapReg).toNat ≤ (s.m.regs p.ri.sp.val).toNat)
    (e : MachEvStep arch abi prog tbl runtime s tr s') : Stays arch prog tbl s s' := by
  obtain ⟨hc, m', rfl, hm⟩ := stub_local hops hf hop (.inl ⟨frame, h⟩) e
  refine .inl ⟨hc, rfl, rfl, le_of_eq_view ?_⟩
  have hne : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → arch.heapReg ≠ d.val :=
    fun d hd e => hargs d hd (e.symm.trans hpR.symm)
  rcases h with ⟨_, rfl⟩ | ⟨src, off, rfl, h0, h8⟩ | ⟨d, _, rfl, hd⟩ | ⟨d, _, rfl, hd⟩
  · rw [step_label hop hm]; exact heapView_congr rfl rfl rfl
  · rw [step_store hop hm]
    replace noWrap := noWrap ⟨_, _, _, rfl⟩
    replace apart := apart ⟨_, _, _, rfl⟩
    have ha : ((s.m.addr p.ri.sp.val off).toNat : Int) = (s.m.regs p.ri.sp.val).toNat + off.val := by
      unfold MState.addr
      rw [signExtend_nonneg h0, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt : off.val.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      omega
    exact heapView_write_outside (a := s.m.addr p.ri.sp.val off) (w := s.m.regs src.val) rfl rfl rfl
      (by omega) (by omega)
  · rw [step_movRR hop hm]
    refine heapView_congr rfl rfl ?_
    simp only [MState.adv, MState.set, Function.update_of_ne (hne d hd)]
  · rw [step_movRI hop hm]
    refine heapView_congr rfl rfl ?_
    simp only [MState.adv, MState.set, Function.update_of_ne (hne d hd)]

/-- **Between a cold stub's branch and its `back` label each step stays.** `st 0` is at the `Jcc`, and no
state up to `J` is back yet. Asked at the branch only, and only of a stub that saves (`stub.slots`: a stack
growth's stub before the frame is up saves nothing): the function's frame does not wrap and is apart from
the young generation (`noWrap`, `apart`). -/
theorem stub_stays (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    (hpR : p.ri.heap.val = arch.heapReg)
    (hargs : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true →
      d.val ≠ p.ri.sp.val ∧ d.val ≠ p.ri.heap.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) {st : Nat → State W} {J : Nat}
    {c : beamc_core.mach.Cond} (hf0 : (st 0).func = f)
    (h0 : mf.ops.val[(st 0).m.pc]? = some (.Jcc c l))
    (hgo : GoesOnAt mf.ops.val (st 0).m.pc stub.back)
    (noWrap : stub.slots.val ≠ [] → ∀ frame, FrameIs p frame →
      ((st 0).m.regs p.ri.sp.val).toNat + frame.val ≤ 2 ^ 64)
    (apart : stub.slots.val ≠ [] → ∀ frame, FrameIs p frame →
      ((st 0).m.regs p.ri.sp.val).toNat + frame.val ≤ (st 0).proc.youngLo.toNat ∨
        ((st 0).m.regs arch.heapReg).toNat ≤ ((st 0).m.regs p.ri.sp.val).toNat)
    (hs : Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st (J + 1))
    (hJ : 0 < J)
    (out : ∀ m, 0 < m → m ≤ J → prog.opAt (st m).func (st m).m.pc ≠ some (.Label stub.back)) :
    Stays arch prog (abiTable (W := W) arch thunkOf unpack exportOf) (st J) (st (J + 1)) := by
  -- the op at every state inside
  have ins : ∀ j, 0 < j → j ≤ J → (st j).func = f ∧ ∃ op, mf.ops.val[(st j).m.pc]? = some op ∧ StubOp p op := by
    intro j a b
    obtain ⟨h1, op, h2, h3⟩ := stub_inside hla hnone hst hops hf0 h0 hgo
      (fun i hi => hs i (by omega)) a (fun m x y => out m x (by omega))
    exact ⟨h1, op, (opAt_of hops h1).symm.trans h2, h3⟩
  obtain ⟨tr0, e0⟩ := hs 0 (by omega)
  obtain ⟨trJ, eJ⟩ := hs J (by omega)
  obtain ⟨hf1, h1 | h1⟩ := jcc_step hops hf0 h0 e0
  · -- taken: the stub's own ops
    obtain ⟨K, N, frame, hfr, H⟩ := stub_phases hla hnone hst
    have lr : Local mf.ops.val (fun k => (st (k + 1)).m) (J - 1) ∧
        Resumes mf.ops.val (fun k => (st (k + 1)).m) (J - 1) := by
      refine ⟨fun i hi op hop hc => ?_, fun i hi op hop hc => ?_⟩
      all_goals
        obtain ⟨g, op', hop', hso⟩ := ins (i + 1) (by omega) (by omega)
        obtain rfl : op' = op := Option.some.inj (hop'.symm.trans hop)
        obtain ⟨tr, e⟩ := hs (i + 1) (by omega)
        obtain ⟨-, g2, g3⟩ := stub_step hops g hop hso e
      · exact g2 hc
      · exact g3 hc
    obtain ⟨pre, call, post, bk⟩ := H (fun k => (st (k + 1)).m) (J - 1) h1 lr.1 lr.2
    have eJ1 : J - 1 + 1 = J := by omega
    obtain ⟨hfJ, -⟩ := ins J hJ (Nat.le_refl J)
    have hltN : J - 1 < N := by
      by_contra hge
      obtain ⟨g, -⟩ := ins (N + 1) (by omega) (by omega)
      exact out (N + 1) (by omega) (by omega) ((opAt_of hops g).trans (bk (by omega)))
    obtain ⟨k1, k2⟩ := jcc_keeps hops hf0 h0 e0
    rcases Nat.lt_trichotomy (J - 1) K with hlt | heq | hgt
    · -- before the call the process is the branch's
      have proc : ∀ j, j ≤ J - 1 → (st (j + 1)).proc = (st 0).proc := by
        intro j
        induction j with
        | zero => exact fun _ => k2
        | succ j ih =>
          intro hj
          obtain ⟨op, hop, hpo, -⟩ := pre j (by omega) (by omega)
          obtain ⟨g, -⟩ := ins (j + 1) (by omega) (by omega)
          obtain ⟨tr, e⟩ := hs (j + 1) (by omega)
          obtain ⟨-, m', e', -⟩ := stub_local (p := p) hops g hop (.inl ⟨frame, hpo⟩) e
          rw [e']
          exact ih (by omega)
      obtain ⟨op, hop, hpo, hsv, hr⟩ := pre (J - 1) (Nat.le_refl _) hlt
      have hP := proc (J - 1) (Nat.le_refl _)
      simp only [eJ1, Nat.zero_add] at hop hr hP
      have rsp : (st J).m.regs p.ri.sp.val = (st 0).m.regs p.ri.sp.val := by
        rw [hr _ fun d hd => (hargs d hd).1, k1]
      have rhp : (st J).m.regs arch.heapReg = (st 0).m.regs arch.heapReg := by
        rw [hr _ fun d hd => hpR ▸ (hargs d hd).2, k1]
      exact pre_stays hops hfJ hpR (fun d hd => (hargs d hd).2) hop hpo
        (fun hw => by rw [rsp]; exact noWrap (hsv hw) frame hfr)
        (fun hw => by rw [rsp, rhp, hP]; exact apart (hsv hw) frame hfr) eJ
    · -- the call
      obtain ⟨sp, co, op, hop, hca⟩ := call (by omega)
      rw [← heq] at hop
      simp only [eJ1] at hop
      have hat := (opAt_of hops hfJ).trans hop
      obtain ⟨cal, hcal⟩ : ∃ cal, (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog
          (st J).func (st J).m.pc = some cal := by
        unfold AbiTable.calleeAt
        rw [hat]
        rcases hca with ⟨_, rfl, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> exact ⟨_, rfl⟩
      exact .inr ⟨cal, hcal, callee_of_stubOp (p := p) hat (.inr (.inl ⟨sp, co, hca⟩)) hcal⟩
    · obtain ⟨op, hop, hpo, hk⟩ := post (J - 1) (Nat.le_refl _) hgt hltN
      simp only [eJ1] at hop
      exact post_stays hops hfJ hpR hop hpo hk eJ
  · -- not taken: at most the jump back
    rcases hgo with hb | hb
    · exact absurd ((opAt_of hops hf1).trans (by rw [h1]; exact hb)) (out 1 Nat.one_pos hJ)
    · have hop1 : mf.ops.val[(st 1).m.pc]? = some (.Jmp stub.back) := by rw [h1]; exact hb
      rcases Nat.lt_or_ge J 2 with h | h
      · obtain rfl : J = 1 := by omega
        exact post_stays (p := p) hops hf1 hpR hop1 (.inr (.inr ⟨_, rfl⟩)) nofun eJ
      · obtain ⟨tr2, e2⟩ := hs 1 (by omega)
        obtain ⟨g, hl2⟩ := jmp_step hops hf1 hop1 e2
        exact absurd ((opAt_of hops g).trans hl2) (out 2 (by omega) h)

end BeamcProofs.CertCheck.SegprodGcStubStays
