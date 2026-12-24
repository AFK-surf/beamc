import BeamcProofs.CertCheck.SegprodGcStubStays
import BeamcProofs.RouteB.Checker.StubLoop

/-!
# The machine's pass through a cold stub, up to its return (GC-TGT, LV)

A macro step at a branch into a cold stub ends where the machine is first at the stub's `back` label. The producer's
collection there is described along its scan (`segSound_gc_stub`: `PreRun`, the call, `PostRun`), so this first return
must be the scan's last jump:

* `stub_lock`: the machine's states against the scan; none before the last jump is at `back`, when no position of the
  scan's rest is (`nb`: `StubLoop.scan_not_back` for an accepted segment);
* `stub_pass`: a run of the machine from the stub's label to its first return: the moves and saves, the call's step,
  the restores, the jump. Before and after the call only registers and this frame's memory change, so the heap view is
  the one at the label up to the call, and the one the call left from there.
-/

namespace BeamcProofs.RouteB.Checker.StubPass

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach
open BeamcProofs.CertCheck.SegprodGcStubTrack
open BeamcProofs.CertCheck.SegprodGcStubRun
open BeamcProofs.CertCheck.SegprodGcStubStays
open BeamcProofs.RouteB.Checker.StubLoop (InRest)

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {frame : Std.I64}

/-! ## The scan at its call -/

/-- The scan up to its last jump, cut at its runtime call `cop`. -/
structure Split (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (frame : Std.I64)
    (i0 : Std.Usize) (a b scE : mach_verify.segprod.StubScan) (cop : beamc_core.mach.MachOp) : Prop where
  pre : Relation.ReflTransGen (PreScan p mf frame) (scan0 i0) a
  call : ScanStep p mf frame a b
  before : a.called = false
  after : b.called = true
  rest : Relation.ReflTransGen (ScanStep p mf frame) b scE
  op : mf.ops.val[a.i.val]? = some cop
  callAt : CallAt scE.sp scE.collects cop

theorem split_of {i0 : Std.Usize} {scE : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) scE) (hc : scE.called = true) :
    ∃ a b cop, Split p mf frame i0 a b scE cop := by
  have split : ∀ {y}, Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) y → y.called = true →
      ∃ a b, Relation.ReflTransGen (PreScan p mf frame) (scan0 i0) a ∧ ScanStep p mf frame a b ∧
        a.called = false ∧ b.called = true ∧ Relation.ReflTransGen (ScanStep p mf frame) b y := by
    intro y hy
    induction hy with
    | refl => intro hc; exact absurd hc (by simp [scan0])
    | @tail x y hx hxy ih =>
      intro hc
      cases hxc : x.called with
      | true =>
        obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := ih hxc
        exact ⟨a, b, h1, h2, h3, h4, h5.tail hxy⟩
      | false => exact ⟨x, y, scan_pre_of_uncalled hx hxc, hxy, hxc, hc, .refl⟩
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := split h hc
  obtain ⟨cop, ho, hca⟩ := callAt_of_scan h2 h3 h4
  obtain ⟨-, e1, e2⟩ := scan_sp_called h5 h4
  exact ⟨a, b, cop, h1, h2, h3, h4, h5, ho, by rw [e1, e2]; exact hca⟩

theorem callOp_of {sp : Std.U32} {co : Bool} {op : beamc_core.mach.MachOp} (h : CallAt sp co op) : CallOp op := by
  rcases h with ⟨sym, rfl, -⟩ | ⟨⟨fr, rfl⟩, -⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem pre_notCall {op : beamc_core.mach.MachOp} (h : PreOp p frame op) : ¬ CallOp op := by
  rintro (⟨_, _, e⟩ | ⟨_, e⟩) <;>
    rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h.symm.trans e

theorem post_notCall {op : beamc_core.mach.MachOp} (h : PostOp p op) : ¬ CallOp op := by
  rintro (⟨_, _, e⟩ | ⟨_, e⟩) <;>
    rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ <;> cases h.symm.trans e

/-! ## The machine's states against the scan -/

/-- **The states of a pass**, from the stub's label (`st 0`): `n1` ops before the call, `n2` after it. -/
theorem stub_lock (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val) {l B : Std.U32}
    {pos0 i0 : Std.Usize} (hpos : p.label_pos.val[l.val]? = some pos0) (hnp : pos0 ≠ mach_verify.segprod.NOPOS)
    (hi0 : pos0 + 1#usize = ok i0) {a b scE : mach_verify.segprod.StubScan} {cop : beamc_core.mach.MachOp}
    (S : Split p mf frame i0 a b scE cop) (hE : mf.ops.val[scE.i.val]? = some (.Jmp B))
    (hbE : scE.back = opt_verify.seg.NONE)
    (nb : ∀ pc, InRest p mf frame scE pc → mf.ops.val[pc]? ≠ some (.Label B)) :
    ∃ n1 n2, ∀ (st : Nat → MState) (J : Nat), mf.ops.val[(st 0).pc]? = some (.Label l) →
      Local mf.ops.val st J → Resumes mf.ops.val st J →
      (∀ j, 0 < j → j ≤ J → j < n1 + n2 + 3 → mf.ops.val[(st j).pc]? ≠ some (.Label B)) ∧
      (1 ≤ J → st 1 = (st 0).adv ∧ (st 1).pc = i0.val) ∧
      (n1 + 1 ≤ J → PreRun p mf frame (scan0 i0) (st 1) a (st (n1 + 1)) ∧ (st (n1 + 1)).pc = a.i.val) ∧
      (n1 + 2 ≤ J → (st (n1 + 2)).pc = b.i.val) ∧
      (n1 + n2 + 2 ≤ J → PostRun p mf frame b (st (n1 + 2)) scE (st (n1 + n2 + 2))) ∧
      (n1 + n2 + 3 ≤ J → ∃ k, mf.ops.val[k]? = some (.Label B) ∧
        st (n1 + n2 + 3) = (st (n1 + n2 + 2)).goto k) := by
  obtain ⟨n1, H1⟩ := pre_track S.pre
  obtain ⟨n2, H2⟩ := post_track_hop hla hnone S.rest hbE S.after
  have hi0v : i0.val = pos0.val + 1 := by
    have := UScalar.add_equiv pos0 1#usize; rw [hi0] at this; simp at this; omega
  have hlab : mach_verify.segprod.label_at p l = ok pos0 := label_at_of_get hpos
  have ncL : ∀ x, ¬ CallOp (.Label x) := by rintro x (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
  have ncJ : ∀ x, ¬ CallOp (.Jmp x) := by rintro x (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
  have hbi : b.i.val = a.i.val + 1 := callAt_next S.call S.before S.after
  refine ⟨n1, n2, fun st J h0 hl hres => ?_⟩
  have hk0 := hla l pos0 (st 0).pc hlab hnp h0
  have e1 : 1 ≤ J → st 1 = (st 0).adv := fun hJ => step_label h0 (hl 0 (by omega) _ h0 (ncL l))
  have p1 : 1 ≤ J → (st 1).pc = i0.val := by
    intro hJ
    rw [e1 hJ]
    simp [MState.adv, hk0, hi0v]
  have T1 := fun hJ : 1 ≤ J => H1 (fun i => st (i + 1)) (J - 1) (p1 hJ) (hl.shift 1)
  have pcall : n1 + 1 ≤ J → PreRun p mf frame (scan0 i0) (st 1) a (st (n1 + 1)) ∧
      (st (n1 + 1)).pc = a.i.val := by
    intro hJ
    have h := (T1 (by omega)).2 (by omega)
    exact ⟨h, preRun_pc h (p1 (by omega))⟩
  have p2 : n1 + 2 ≤ J → (st (n1 + 2)).pc = b.i.val := by
    intro hJ
    have h1 := (pcall (by omega)).2
    have h2 := hres (n1 + 1) (by omega) cop (by rw [h1]; exact S.op) (callOp_of S.callAt)
    rw [show n1 + 1 + 1 = n1 + 2 by omega] at h2
    rw [h2, h1, hbi]
  have b0 : n1 + 2 ≤ J → (st (0 + (n1 + 2))).pc = b.i.val := by
    intro hJ
    rw [Nat.zero_add]
    exact p2 hJ
  have T2 := fun hJ : n1 + 2 ≤ J =>
    H2 (fun i => st (i + (n1 + 2))) (J - (n1 + 2)) (b0 hJ) (hl.shift (n1 + 2))
  have pend : n1 + n2 + 2 ≤ J → PostRun p mf frame b (st (n1 + 2)) scE (st (n1 + n2 + 2)) := by
    intro hJ
    have h : PostRun p mf frame b (st (0 + (n1 + 2))) scE (st (n2 + (n1 + 2))) := (T2 (by omega)).2 (by omega)
    rwa [Nat.zero_add, show n2 + (n1 + 2) = n1 + n2 + 2 by omega] at h
  refine ⟨fun j hj0 hj hjN => ?_, fun h => ⟨e1 h, p1 h⟩, pcall, p2, pend, fun hN => ?_⟩
  · rcases Nat.lt_or_ge j (n1 + 2) with hlt | hge
    · obtain ⟨sc', hr, hp⟩ := (T1 (by omega)).1 (j - 1) (by omega) (by omega)
      have hpc : (st j).pc = sc'.i.val := by
        have e : (st (j - 1 + 1)).pc = sc'.i.val := preRun_pc hp (p1 (by omega))
        rwa [show j - 1 + 1 = j by omega] at e
      exact nb _ ⟨sc', (preScan_scan hr).trans (.head S.call S.rest), .inl hpc⟩
    · obtain ⟨sc', m, hr, hp, hm⟩ := (T2 (by omega)).1 (j - (n1 + 2)) (by omega) (by omega)
      replace hm : st j = m ∨ ∃ k l, st j = m.goto k ∧ mf.ops.val[k]? = some (.Label l) ∧
          HopAt p mf frame scE k l := by
        have := hm
        rwa [show j - (n1 + 2) + (n1 + 2) = j by omega] at this
      have hpcm := postRun_pc hla hnone hp S.after (b0 (by omega))
      rcases hm with e | ⟨k, x, e, hk, hcut, y, hy, hyi⟩
      · exact nb _ ⟨sc', hr, .inl (by rw [e]; exact hpcm)⟩
      · rw [e]
        exact nb k ⟨y, hy, .inr ⟨x, hk, hcut, hyi⟩⟩
  · have hpc : (st (n1 + n2 + 2)).pc = scE.i.val := postRun_pc hla hnone (pend (by omega)) S.after (p2 (by omega))
    have hj : mf.ops.val[(st (n1 + n2 + 2)).pc]? = some (.Jmp B) := by rw [hpc]; exact hE
    obtain ⟨k, hk, e⟩ := step_jmp hj (hl (n1 + n2 + 2) (by omega) _ hj (ncJ _))
    exact ⟨k, hk, e⟩

/-! ## The heap view across the stub's own ops -/

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W} {thunkOf : Nat → Option ThunkKind}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

theorem with_m {s t : State W} {x m' : MState} (h : s = { t with m := x }) :
    ({ s with m := m' } : State W) = { t with m := m' } := by
  rw [h]

/-- An op after the call keeps the view. -/
theorem post_view {s : State W} {m' : MState} {ops : List beamc_core.mach.MachOp} {op : beamc_core.mach.MachOp}
    (hpR : p.ri.heap.val = arch.heapReg) (hop : ops[s.m.pc]? = some op) (h : PostOp p op) (hk : KeepsHeap p op)
    (hm : MachStep ops s.m m') : heapView arch prog { s with m := m' } = heapView arch prog s := by
  rcases h with ⟨_, rfl⟩ | ⟨d, o, rfl, -⟩ | ⟨_, rfl⟩
  · rw [step_label hop hm]; exact heapView_congr rfl rfl rfl
  · rw [step_load hop hm]
    refine heapView_congr rfl rfl ?_
    have hne : arch.heapReg ≠ d.val := fun e => hk _ _ _ rfl (e.symm.trans hpR.symm)
    simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne hne]
  · obtain ⟨k, -, e⟩ := step_jmp hop hm
    rw [e]; exact heapView_congr rfl rfl rfl

/-- An op after the call writes no memory. -/
theorem post_mem {m m' : MState} {ops : List beamc_core.mach.MachOp} {op : beamc_core.mach.MachOp}
    (hop : ops[m.pc]? = some op) (h : PostOp p op) (hm : MachStep ops m m') : m'.mem = m.mem := by
  rcases h with ⟨_, rfl⟩ | ⟨d, o, rfl, -⟩ | ⟨_, rfl⟩
  · rw [step_label hop hm]; rfl
  · rw [step_load hop hm]; rfl
  · obtain ⟨k, -, e⟩ := step_jmp hop hm
    rw [e]; rfl

/-- An op before the call keeps the view: a save goes to this frame, apart from the young generation. -/
theorem pre_view {s : State W} {m' : MState} {ops : List beamc_core.mach.MachOp} {op : beamc_core.mach.MachOp}
    (hpR : p.ri.heap.val = arch.heapReg)
    (hargs : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ p.ri.heap.val)
    (hop : ops[s.m.pc]? = some op) (h : PreOp p frame op)
    (room : (∃ src off, op = .Store src p.ri.sp off) → (s.m.regs p.ri.sp.val).toNat + frame.val ≤ 2 ^ 64 ∧
      ((s.m.regs p.ri.sp.val).toNat + frame.val ≤ s.proc.youngLo.toNat ∨
        (s.m.regs arch.heapReg).toNat ≤ (s.m.regs p.ri.sp.val).toNat))
    (hm : MachStep ops s.m m') : heapView arch prog { s with m := m' } = heapView arch prog s := by
  have hne : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → arch.heapReg ≠ d.val :=
    fun d hd e => hargs d hd (e.symm.trans hpR.symm)
  rcases h with ⟨_, rfl⟩ | ⟨src, off, rfl, h0, h8⟩ | ⟨d, _, rfl, hd⟩ | ⟨d, _, rfl, hd⟩
  · rw [step_label hop hm]; exact heapView_congr rfl rfl rfl
  · obtain ⟨noWrap, apart⟩ := room ⟨_, _, rfl⟩
    rw [step_store hop hm]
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

/-- An op after the call keeps SP and `ctx`. -/
theorem post_keep {m m' : MState} {ops : List beamc_core.mach.MachOp} {op : beamc_core.mach.MachOp}
    (hop : ops[m.pc]? = some op) (h : PostOp p op) (hm : MachStep ops m m') :
    m'.regs p.ri.sp.val = m.regs p.ri.sp.val ∧ m'.regs p.ri.ctx.val = m.regs p.ri.ctx.val := by
  rcases h with ⟨_, rfl⟩ | ⟨d, o, rfl, h1, h2⟩ | ⟨_, rfl⟩
  · rw [step_label hop hm]; exact ⟨rfl, rfl⟩
  · rw [step_load hop hm]
    exact ⟨by simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne (Ne.symm h1)],
      by simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne (Ne.symm h2)]⟩
  · obtain ⟨k, -, e⟩ := step_jmp hop hm
    rw [e]; exact ⟨rfl, rfl⟩

/-! ## The pass -/

/-- **A pass of the machine through a cold stub** from its label (`st 0`) to `back` (`st J`), its call at `K`: `mF` is
the machine at the last jump. -/
structure Pass (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (frame : Std.I64) (i0 : Std.Usize)
    (scE : mach_verify.segprod.StubScan) (B : Std.U32) (st : Nat → State W) (J K : Nat)
    (a b : mach_verify.segprod.StubScan) (cop : beamc_core.mach.MachOp) (mF : MState) : Prop where
  split : Split p mf frame i0 a b scE cop
  one : 1 ≤ K
  lt : K + 1 < J
  first : (st 1).m = (st 0).m.adv ∧ (st 1).m.pc = i0.val
  pre : PreRun p mf frame (scan0 i0) (st 1).m a (st K).m
  atCall : (st K).m.pc = a.i.val
  step : ∃ tr, MachEvStep arch abi prog tbl runtime (st K) tr (st (K + 1))
  resumed : (st (K + 1)).m.pc = b.i.val
  post : PostRun p mf frame b (st (K + 1)).m scE mF
  before : st K = { st 0 with m := (st K).m }
  after : ∃ k, mf.ops.val[k]? = some (.Label B) ∧ st J = { st (K + 1) with m := mF.goto k }
  regs : ∀ r : Nat, (∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r) →
    (st K).m.regs r = (st 0).m.regs r
  /-- SP and `ctx` from the call on. -/
  kept : (st J).m.regs p.ri.sp.val = (st (K + 1)).m.regs p.ri.sp.val ∧
    (st J).m.regs p.ri.ctx.val = (st (K + 1)).m.regs p.ri.ctx.val
  viewPre : heapView arch prog (st K) = heapView arch prog (st 0)
  viewPost : heapView arch prog (st J) = heapView arch prog (st (K + 1))
  /-- The ops before the call. -/
  quiet : ∀ j, j < K → (st j).func = (st 0).func ∧ ∃ fr op, mf.ops.val[(st j).m.pc]? = some op ∧ PreOp p fr op
  /-- Nothing is written from the call on. -/
  postMem : (st J).m.mem = (st (K + 1)).m.mem

/-- **The run from a stub's label to its first return is a pass.** `st 0` is at the label, `l ≠ B`; where the
stub saves a register the frame does not wrap and is apart from the young generation (`room`; a stack growth saves
nothing, and comes before the frame is set up). -/
theorem stub_pass (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    (hpR : p.ri.heap.val = arch.heapReg)
    (hargs : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true →
      d.val ≠ p.ri.sp.val ∧ d.val ≠ p.ri.heap.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) (hne : l ≠ stub.back)
    {pos0 i0 : Std.Usize} (hpos : p.label_pos.val[l.val]? = some pos0) (hnp : pos0 ≠ mach_verify.segprod.NOPOS)
    (hi0 : pos0 + 1#usize = ok i0) {scE : mach_verify.segprod.StubScan}
    (hrun : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) scE) (hcE : scE.called = true)
    (hE : mf.ops.val[scE.i.val]? = some (.Jmp stub.back)) (hbE : scE.back = opt_verify.seg.NONE)
    (nb : ∀ pc, InRest p mf frame scE pc → mf.ops.val[pc]? ≠ some (.Label stub.back)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) {st : Nat → State W} {J : Nat} (hf0 : (st 0).func = f)
    (h0 : mf.ops.val[(st 0).m.pc]? = some (.Label l))
    (room : ∀ fr, FrameIs p fr → ∀ j, j < J →
      (∃ src off, mf.ops.val[(st j).m.pc]? = some (.Store src p.ri.sp off)) →
      ((st j).m.regs p.ri.sp.val).toNat + fr.val ≤ 2 ^ 64 ∧
        (((st j).m.regs p.ri.sp.val).toNat + fr.val ≤ (st j).proc.youngLo.toNat ∨
          ((st j).m.regs arch.heapReg).toNat ≤ ((st j).m.regs p.ri.sp.val).toNat))
    (hs : Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st J)
    (hJ : mf.ops.val[(st J).m.pc]? = some (.Label stub.back))
    (first : ∀ j, 0 < j → j < J → mf.ops.val[(st j).m.pc]? ≠ some (.Label stub.back)) :
    (∀ j, j ≤ J → (st j).func = f) ∧ ∃ K a b cop mF,
      Pass arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime p mf frame i0 scE stub.back st J K
        a b cop mF := by
  obtain ⟨a, b, cop, S⟩ := split_of hrun hcE
  obtain ⟨n1, n2, H⟩ := stub_lock hla hnone hpos hnp hi0 S hE hbE nb
  obtain ⟨N, HN⟩ := stub_run (arch := arch) (abi := abi) (runtime := runtime) (W := W)
    (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf) hla hnone hst hops
  obtain ⟨hf, hso, hb⟩ := HN st J hf0 h0 hs
  have off0 : mf.ops.val[(st 0).m.pc]? ≠ some (.Label stub.back) := by
    rw [h0]
    intro e
    cases e
    exact hne rfl
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with rfl | h
    · exact absurd hJ off0
    · exact h
  have notB : ∀ j, j < J → mf.ops.val[(st j).m.pc]? ≠ some (.Label stub.back) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact off0
    · exact first j h hj
  have hJN : J ≤ N := by
    by_contra hc
    exact notB N (by omega) (hb (by omega))
  have hfn : ∀ j, j ≤ J → (st j).func = f := fun j hj => hf j hj (by omega)
  have lr : Local mf.ops.val (fun k => (st k).m) J ∧ Resumes mf.ops.val (fun k => (st k).m) J := by
    refine ⟨fun i hi op hop hc => ?_, fun i hi op hop hc => ?_⟩
    all_goals
      obtain ⟨op', hop', hsop⟩ := hso i (by omega) (by omega)
      obtain rfl : op' = op := Option.some.inj (hop'.symm.trans hop)
      obtain ⟨tr, e⟩ := hs i hi
      obtain ⟨-, g2, g3⟩ := stub_step hops (hfn i (by omega)) hop hsop e
    · exact g2 hc
    · exact g3 hc
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := H (fun k => (st k).m) J h0 lr.1 lr.2
  have eJ : J = n1 + n2 + 3 := by
    rcases Nat.lt_trichotomy J (n1 + n2 + 3) with h | h | h
    · exact absurd hJ (g0 J hJ0 (Nat.le_refl J) h)
    · exact h
    · obtain ⟨k, hk, e⟩ := g5 (by omega)
      have e' : (st (n1 + n2 + 3)).m = _ := e
      refine absurd ?_ (notB (n1 + n2 + 3) h)
      rw [e']
      exact hk
  obtain ⟨K, N', fr, hfr, P⟩ := stub_phases hla hnone hst
  obtain ⟨p1, -, p3, p4⟩ := P (fun k => (st k).m) J h0 lr.1 lr.2
  have hN' : J ≤ N' := by
    by_contra hc
    exact notB N' (by omega) (p4 (by omega))
  have hcc : CallOp cop := callOp_of S.callAt
  have hc : mf.ops.val[(st (n1 + 1)).m.pc]? = some cop := by
    rw [show (st (n1 + 1)).m.pc = a.i.val from (g2 (by omega)).2]
    exact S.op
  have hK : K = n1 + 1 := by
    rcases Nat.lt_trichotomy K (n1 + 1) with h | h | h
    · obtain ⟨op, ho, hp, -⟩ := p3 (n1 + 1) (by omega) h (by omega)
      cases Option.some.inj (ho.symm.trans hc)
      exact absurd hcc (post_notCall hp)
    · exact h
    · obtain ⟨op, ho, hp, -⟩ := p1 (n1 + 1) (by omega) h
      cases Option.some.inj (ho.symm.trans hc)
      exact absurd hcc (pre_notCall hp)
  -- up to the call
  have pre : ∀ j, j ≤ n1 + 1 → st j = { st 0 with m := (st j).m } ∧
      heapView arch prog (st j) = heapView arch prog (st 0) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨op, hop, hpo, -⟩ := p1 j (by omega) (by omega)
      obtain ⟨tr, e⟩ := hs j (by omega)
      obtain ⟨-, m', e', hm⟩ := stub_local (p := p) hops (hfn j (by omega)) hop (.inl ⟨fr, hpo⟩) e
      refine ⟨?_, ?_⟩
      · rw [show (st (j + 1)).m = m' by rw [e'], e']
        exact with_m i1
      · rw [e', pre_view (p := p) hpR (fun d hd => (hargs d hd).2) hop hpo (fun ⟨src, off, e0⟩ =>
          room fr hfr j (by omega) ⟨src, off, by rw [← e0]; exact hop⟩) hm]
        exact i2
  -- after it
  have post : ∀ j, n1 + 2 + j ≤ J → st (n1 + 2 + j) = { st (n1 + 2) with m := (st (n1 + 2 + j)).m } ∧
      heapView arch prog (st (n1 + 2 + j)) = heapView arch prog (st (n1 + 2)) ∧
      (st (n1 + 2 + j)).m.regs p.ri.sp.val = (st (n1 + 2)).m.regs p.ri.sp.val ∧
      (st (n1 + 2 + j)).m.regs p.ri.ctx.val = (st (n1 + 2)).m.regs p.ri.ctx.val ∧
      (st (n1 + 2 + j)).m.mem = (st (n1 + 2)).m.mem := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
      obtain ⟨op, hop, hpo, hkh⟩ := p3 (n1 + 2 + j) (by omega) (by omega) (by omega)
      obtain ⟨tr, e⟩ := hs (n1 + 2 + j) (by omega)
      obtain ⟨-, m', e', hm⟩ := stub_local (p := p) hops (hfn _ (by omega)) hop (.inr hpo) e
      have e2 : st (n1 + 2 + (j + 1)) = { st (n1 + 2 + j) with m := m' } := e'
      obtain ⟨k1, k2⟩ := post_keep (p := p) hop hpo hm
      refine ⟨?_, ?_, by rw [e2]; exact k1.trans i3, by rw [e2]; exact k2.trans i4,
        by rw [e2]; exact (post_mem (p := p) hop hpo hm).trans i5⟩
      · rw [show (st (n1 + 2 + (j + 1))).m = m' by rw [e2], e2]
        exact with_m i1
      · rw [e2, post_view (p := p) hpR hop hpo hkh hm]
        exact i2
  obtain ⟨k, hk, e⟩ := g5 (by omega)
  obtain ⟨q1, q2, q3⟩ := post (n2 + 1) (by omega)
  have eJ' : n1 + 2 + (n2 + 1) = J := by omega
  rw [eJ'] at q1 q2 q3
  have hmJ : (st J).m = (st (n1 + n2 + 2)).m.goto k := by
    rw [eJ]
    exact e
  refine ⟨hfn, n1 + 1, a, b, cop, (st (n1 + n2 + 2)).m, ?_⟩
  exact
    { split := S
      one := by omega
      lt := by omega
      first := g1 (by omega)
      pre := (g2 (by omega)).1
      atCall := (g2 (by omega)).2
      step := hs (n1 + 1) (by omega)
      resumed := g3 (by omega)
      post := g4 (by omega)
      before := (pre _ (Nat.le_refl _)).1
      after := ⟨k, hk, by rw [← hmJ]; exact q1⟩
      regs := fun r hr => by
        -- the last op before the call is at `n1`
        rcases Nat.eq_zero_or_pos n1 with h | h
        · subst h
          rw [show (st (0 + 1)).m = (st 0).m.adv from (g1 (by omega)).1]
          rfl
        · have hp : PreRun p mf frame (scan0 i0) (st 1).m a (st (n1 + 1)).m := (g2 (by omega)).1
          rw [pre_run_reg hr hp (g1 (by omega)).2, show (st 1).m = (st 0).m.adv from (g1 (by omega)).1]
          rfl
      kept := ⟨q3.1, q3.2.1⟩
      viewPre := (pre _ (Nat.le_refl _)).2
      viewPost := q2
      quiet := fun j hj => by
        obtain ⟨op, hop, hpo, -⟩ := p1 j (by omega) (by omega)
        exact ⟨(hfn j (by omega)).trans hf0.symm, fr, op, hop, hpo⟩
      postMem := q3.2.2 }

end BeamcProofs.RouteB.Checker.StubPass
