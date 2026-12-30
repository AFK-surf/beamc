import BeamcProofs.CertCheck.SegprodGcStubStays

/-!
# Inside a cold stub no local step changes the heap register (HEAP-BUMP-8 at a stub's ops; LV)

`SegprodGcStubStays.stub_phases` gives the op at every position between a `Jcc` to a cold stub and the stub's `back`
label: before the call a save or an argument move, after it a restore of no heap register. `stub_keeps_heap` reads the
machine's step off it. Unlike `stub_stays` it asks nothing of where the frame is.
-/

namespace BeamcProofs.CertCheck.SegprodGcStubKeeps

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach
open BeamcProofs.CertCheck.SegprodGcStubTrack
open BeamcProofs.CertCheck.SegprodGcStubRun
open BeamcProofs.CertCheck.SegprodGcStubStays

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {frame : Std.I64}
  {ops : List beamc_core.mach.MachOp} {m m' : MState} {r : Nat}

/-- An op before the call writes argument registers only. -/
theorem pre_keeps (hargs : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r)
    {op : beamc_core.mach.MachOp} (hop : ops[m.pc]? = some op) (h : PreOp p frame op) (step : MachStep ops m m') :
    m'.regs r = m.regs r := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨d, _, rfl, hd⟩ | ⟨d, _, rfl, hd⟩
  · rw [step_label hop step]; rfl
  · rw [step_store hop step]; rfl
  · rw [step_movRR hop step]
    simp only [MState.adv, MState.set, Function.update_of_ne (hargs d hd).symm]
  · rw [step_movRI hop step]
    simp only [MState.adv, MState.set, Function.update_of_ne (hargs d hd).symm]

/-- An op after the call restores no heap register. -/
theorem post_keeps (hr : p.ri.heap.val = r) {op : beamc_core.mach.MachOp} (hop : ops[m.pc]? = some op)
    (h : PostOp p op) (hk : KeepsHeap p op) (step : MachStep ops m m') : m'.regs r = m.regs r := by
  rcases h with ⟨_, rfl⟩ | ⟨d, _, rfl, -⟩ | ⟨_, rfl⟩
  · rw [step_label hop step]; rfl
  · have hne : r ≠ d.val := fun e => hk _ _ _ rfl (e.symm.trans hr.symm)
    rw [step_load hop step]
    simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne hne]
  · obtain ⟨_, -, e⟩ := step_jmp hop step
    rw [e]; rfl

/-- The stub's call is no local step. -/
theorem call_no_step {sp : Std.U32} {co : Bool} {op : beamc_core.mach.MachOp} (hop : ops[m.pc]? = some op)
    (h : CallAt sp co op) (step : MachStep ops m m') : False := by
  rcases h with ⟨_, rfl, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> cases step <;> simp_all

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime W}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **Between a cold stub's branch and its `back` label a local step keeps the heap register.** `st 0` is at the `Jcc`,
and no state up to `J` is back yet. -/
theorem stub_keeps_heap (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    (hpR : p.ri.heap.val = arch.heapReg)
    (hargs : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ p.ri.heap.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) {st : Nat → State W} {J : Nat}
    {c : beamc_core.mach.Cond} (hf0 : (st 0).func = f)
    (h0 : mf.ops.val[(st 0).m.pc]? = some (.Jcc c l))
    (hgo : GoesOnAt mf.ops.val (st 0).m.pc stub.back)
    (hs : Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st J) (hJ : 0 < J)
    (out : ∀ m, 0 < m → m ≤ J → prog.opAt (st m).func (st m).m.pc ≠ some (.Label stub.back))
    {m' : MState} (step : MachStep mf.ops.val (st J).m m') :
    m'.regs arch.heapReg = (st J).m.regs arch.heapReg := by
  -- the op at every state inside
  have ins : ∀ j, 0 < j → j ≤ J → (st j).func = f ∧ ∃ op, mf.ops.val[(st j).m.pc]? = some op ∧ StubOp p op := by
    intro j a b
    obtain ⟨h1, op, h2, h3⟩ := stub_inside hla hnone hst hops hf0 h0 hgo
      (fun i hi => hs i (by omega)) a (fun m x y => out m x (by omega))
    exact ⟨h1, op, (opAt_of hops h1).symm.trans h2, h3⟩
  obtain ⟨tr0, e0⟩ := hs 0 hJ
  obtain ⟨hf1, h1 | h1⟩ := jcc_step hops hf0 h0 e0
  · -- taken: the stub's own ops
    obtain ⟨K, N, frame, -, H⟩ := stub_phases hla hnone hst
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
    have hltN : J - 1 < N := by
      by_contra hge
      obtain ⟨g, -⟩ := ins (N + 1) (by omega) (by omega)
      exact out (N + 1) (by omega) (by omega) ((opAt_of hops g).trans (bk (by omega)))
    rcases Nat.lt_trichotomy (J - 1) K with hlt | heq | hgt
    · obtain ⟨op, hop, hpo, -⟩ := pre (J - 1) (Nat.le_refl _) hlt
      simp only [eJ1] at hop
      exact pre_keeps (fun d hd => hpR ▸ hargs d hd) hop hpo step
    · obtain ⟨sp, co, op, hop, hca⟩ := call (by omega)
      rw [← heq] at hop
      simp only [eJ1] at hop
      exact (call_no_step hop hca step).elim
    · obtain ⟨op, hop, hpo, hk⟩ := post (J - 1) (Nat.le_refl _) hgt hltN
      simp only [eJ1] at hop
      exact post_keeps hpR hop hpo hk step
  · -- not taken: at most the jump back
    rcases hgo with hb | hb
    · exact absurd ((opAt_of hops hf1).trans (by rw [h1]; exact hb)) (out 1 Nat.one_pos hJ)
    · have hop1 : mf.ops.val[(st 1).m.pc]? = some (.Jmp stub.back) := by rw [h1]; exact hb
      rcases Nat.lt_or_ge J 2 with h | h
      · obtain rfl : J = 1 := by omega
        exact post_keeps (p := p) hpR hop1 (.inr (.inr ⟨_, rfl⟩)) nofun step
      · obtain ⟨tr2, e2⟩ := hs 1 (by omega)
        obtain ⟨g, hl2⟩ := jmp_step hops hf1 hop1 e2
        exact absurd ((opAt_of hops g).trans hl2) (out 2 (by omega) h)

end BeamcProofs.CertCheck.SegprodGcStubKeeps
