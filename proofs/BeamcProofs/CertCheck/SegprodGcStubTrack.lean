import BeamcProofs.CertCheck.SegprodGcStubMach

/-!
# The machine's states inside a cold stub (T6; G7)

`SegprodGcStubMach` describes the machine at the end of a run in lock step with the producer's scan
(`PreRun` up to the runtime call, `PostRun` after it). Here the lock step is built from an actual
trajectory `st 0, st 1, …`: at every op but the runtime call the machine takes its own step
(`Local`), and the scan says which op is next. The trajectory may stop anywhere (`J`), so every
state inside the stub is covered:

* `pre_track`: from the stub's first op (`st 0`) each state up to the call is a `PreRun`'s end, and
  the state at the call is the scan's at its call;
* `post_track`: from the state after the call each state up to the `Jmp back` is a `PostRun`'s end, or
  is between the jump into another stub's shared restore tail and that tail's label (`PostRun.hop`
  counts the two steps as one); the state at the `Jmp back` is the scan's just before it;
* `stub_pre_state` / `stub_post_state`: the invariants there (`PreInv` against `st 0`, every register
  that is no argument register kept; `PostInv` against the state after the call).

So the runs `segSound_gc_stub` asks for exist for every trajectory through the stub.
-/

namespace BeamcProofs.CertCheck.SegprodGcStubTrack

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {frame : Std.I64}

/-- The stub's runtime call. -/
def CallOp (op : beamc_core.mach.MachOp) : Prop :=
  (∃ sym safepoint, op = .CallRt sym safepoint) ∨ ∃ fr, op = .GrowStack fr

/-- For `J` steps, the trajectory takes the machine's own step at every op but the runtime call. -/
def Local (ops : List beamc_core.mach.MachOp) (st : Nat → MState) (J : Nat) : Prop :=
  ∀ i, i < J → ∀ op, ops[(st i).pc]? = some op → ¬ CallOp op → MachStep ops (st i) (st (i + 1))

theorem Local.shift {ops : List beamc_core.mach.MachOp} {st : Nat → MState} {J : Nat} (k : Nat)
    (h : Local ops st J) : Local ops (fun i => st (i + k)) (J - k) := by
  intro i hi op hop hc
  have := h (i + k) (by omega) op hop hc
  rwa [show i + k + 1 = i + 1 + k by omega] at this

theorem scanStep_saves {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) x y) : x.saves.val <+: y.saves.val := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ hs ih => exact ih.trans (scan_saves_prefix hs)

theorem scanStep_loads {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) x y) : x.loads.val <+: y.loads.val := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ hs ih => exact ih.trans (scan_loads_prefix hs)

theorem preScan_scan {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (PreScan p mf frame) x y) :
    Relation.ReflTransGen (ScanStep p mf frame) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.1

/-- **The trajectory up to the call**, in lock step with the scan. -/
theorem pre_track {sc a : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (PreScan p mf frame) sc a) :
    ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val → Local mf.ops.val st J →
      ∃ n, (∀ j, j ≤ J → j ≤ n → ∃ sc', Relation.ReflTransGen (PreScan p mf frame) sc' a ∧
          PreRun p mf frame sc (st 0) sc' (st j)) ∧
        (n ≤ J → PreRun p mf frame sc (st 0) a (st n)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro st J _ _
    refine ⟨0, fun j _ hj => ⟨a, .refl, ?_⟩, fun _ => .refl⟩
    obtain rfl : j = 0 := by omega
    exact .refl
  | @head sc sc1 hs hrest ih =>
    intro st J hpc hl
    cases J with
    | zero =>
      refine ⟨1, fun j hj _ => ⟨sc, .head hs hrest, ?_⟩, fun h => absurd h (by omega)⟩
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
      obtain ⟨n, h1, h2⟩ := ih (fun i => st (i + 1)) J hpc1 (hl.shift 1)
      refine ⟨n + 1, fun j hj hjn => ?_, fun hn => .step hscan hc hstep (h2 (by omega))⟩
      cases j with
      | zero => exact ⟨sc, .head ⟨hscan, hc⟩ hrest, .refl⟩
      | succ j =>
        obtain ⟨sc', hr, hp⟩ := h1 j (by omega) (by omega)
        exact ⟨sc', hr, .step hscan hc hstep hp⟩

/-- **The trajectory after the call**, in lock step with the scan, to the `Jmp back`. -/
theorem post_track (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {sc scE : mach_verify.segprod.StubScan} (h : Relation.ReflTransGen (ScanStep p mf frame) sc scE)
    (hE : scE.back = opt_verify.seg.NONE) :
    sc.called = true → ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val →
      Local mf.ops.val st J →
      ∃ n, (∀ j, j ≤ J → j ≤ n → ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
          PostRun p mf frame sc (st 0) sc' m ∧ (st j = m ∨ ∃ k, st j = m.goto k)) ∧
        (n ≤ J → PostRun p mf frame sc (st 0) scE (st n)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ st J _ _
    refine ⟨0, fun j _ hj => ⟨scE, st 0, .refl, .refl, .inl ?_⟩, fun _ => .refl⟩
    obtain rfl : j = 0 := by omega
    rfl
  | @head sc sc1 hs hrest ih =>
    intro hc st J hpc hl
    have hb1 : sc1.back = opt_verify.seg.NONE := by
      rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨_, h1, _⟩
      · exact hE
      · exact h1.1
    have hc1 : sc1.called = true := scan_called_mono hs hc
    have at0 : ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
        PostRun p mf frame sc (st 0) sc' m ∧ (st 0 = m ∨ ∃ k, st 0 = m.goto k) :=
      ⟨sc, st 0, .head hs hrest, .refl, .inl rfl⟩
    cases J with
    | zero =>
      refine ⟨1, fun j hj _ => ?_, fun h => absurd h (by omega)⟩
      obtain rfl : j = 0 := by omega
      exact at0
    | succ J =>
      obtain ⟨-, op, hop, hso⟩ := id hs
      have hstep : ¬ CallOp op → MachStep mf.ops.val (st 0) (st 1) :=
        hl 0 (by omega) op (by rw [hpc]; exact hop)
      -- an op that is no jump: one machine step
      have one : (∀ l, op ≠ .Jmp l) → ¬ CallOp op → (st 1).pc = sc1.i.val →
          ∃ n, (∀ j, j ≤ J + 1 → j ≤ n → ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
              PostRun p mf frame sc (st 0) sc' m ∧ (st j = m ∨ ∃ k, st j = m.goto k)) ∧
            (n ≤ J + 1 → PostRun p mf frame sc (st 0) scE (st n)) := by
        intro hnj hcop hpc1
        have hnj' : ∀ l, mf.ops.val[sc.i.val]? ≠ some (.Jmp l) := by
          intro l e; rw [hop] at e; exact hnj l (Option.some.inj e)
        obtain ⟨n, h1, h2⟩ := ih hc1 (fun i => st (i + 1)) J hpc1 (hl.shift 1)
        refine ⟨n + 1, fun j hj hjn => ?_, fun hn => .step hs hb1 hnj' (hstep hcop) (h2 (by omega))⟩
        cases j with
        | zero => exact at0
        | succ j =>
          obtain ⟨sc', m, hr, hp, hm⟩ := h1 j (by omega) (by omega)
          exact ⟨sc', m, hr, .step hs hb1 hnj' (hstep hcop) hp, hm⟩
      cases op with
      | Label x =>
        obtain ⟨-, -, hi, -⟩ := hso
        have hcop : ¬ CallOp (.Label x) := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        refine one (fun l h => by cases h) hcop ?_
        rw [step_label (by rw [hpc]; exact hop) (hstep hcop)]
        simp [MState.adv, hpc, hi]
      | Load d b o =>
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
        have hcop : ¬ CallOp (.Load d b o) := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        refine one (fun l h => by cases h) hcop ?_
        rw [step_load (by rw [hpc]; exact hop) (hstep hcop)]
        simp [MState.adv, MState.load64, MState.set, hpc, hi]
      | Jmp l =>
        obtain ⟨-, -, -, -, -, -, -, -, -, -, hhop⟩ := hso
        have hcop : ¬ CallOp (.Jmp l) := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        have s1 := hstep hcop
        obtain ⟨k, hk, e1⟩ := step_jmp (by rw [hpc]; exact hop) s1
        have hl0 : l ≠ opt_verify.seg.NONE := by
          rintro rfl
          exact hnone k hk
        rcases hhop with ⟨-, -, -, t, ht, htn, hi, -, -⟩ | ⟨-, -, hb⟩
        · have hkt := hla l t k ht htn hk
          have at1 : ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
              PostRun p mf frame sc (st 0) sc' m ∧ (st 1 = m ∨ ∃ k, st 1 = m.goto k) :=
            ⟨sc, st 0, .head hs hrest, .refl, .inr ⟨k, e1⟩⟩
          cases J with
          | zero =>
            refine ⟨2, fun j hj _ => ?_, fun h => absurd h (by omega)⟩
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact at0
            · exact at1
          | succ J =>
            have hl2 : mf.ops.val[(st 1).pc]? = some (.Label l) := by
              rw [e1]; simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk
            have s2 := hl 1 (by omega) _ hl2 (by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h)
            have hpc2 : (st 2).pc = sc1.i.val := by
              rw [step_label hl2 s2, e1]
              simp [MState.adv, MState.goto, hkt, hi]
            obtain ⟨n, h1, h2⟩ := ih hc1 (fun i => st (i + 2)) J hpc2 (hl.shift 2)
            refine ⟨n + 2, fun j hj hjn => ?_, fun hn => .hop hs hb1 hop s1 s2 (h2 (by omega))⟩
            match j with
            | 0 => exact at0
            | 1 => exact at1
            | j + 2 =>
              obtain ⟨sc', m, hr, hp, hm⟩ := h1 j (by omega) (by omega)
              exact ⟨sc', m, hr, .hop hs hb1 hop s1 s2 hp, hm⟩
        · rw [hb] at hb1
          exact absurd hb1 hl0
      | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
      | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
      | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
      | CallRt sym safepoint => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
      | GrowStack fr => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
      | _ => exact hso.elim

/-- **Every state of the stub up to its runtime call**, against the state at its first op. -/
theorem stub_pre_state (hargs : ArgsApart p) {sc0 a scE : mach_verify.segprod.StubScan}
    (h0s : sc0.saves.val = []) (h0m : sc0.moved = false)
    (hpre : Relation.ReflTransGen (PreScan p mf frame) sc0 a)
    (hrest : Relation.ReflTransGen (ScanStep p mf frame) a scE) (hfin : SavesApart scE.saves)
    (st : Nat → MState) (J : Nat) (hpc : (st 0).pc = sc0.i.val) (hl : Local mf.ops.val st J) :
    ∃ n, (∀ j, j ≤ J → j ≤ n → ∃ saves moved, saves <+: scE.saves.val ∧
        PreInv p.ri.sp.val p.ri.ctx.val (st 0) (st j) saves moved ∧
        ∀ r : Nat, (∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r) →
          (st j).regs r = (st 0).regs r) ∧
      (n ≤ J → PreRun p mf frame sc0 (st 0) a (st n)) := by
  obtain ⟨n, h1, h2⟩ := pre_track hpre st J hpc hl
  refine ⟨n, fun j hj hjn => ?_, h2⟩
  obtain ⟨sc', hr, hp⟩ := h1 j hj hjn
  have hsv := (scanStep_saves (preScan_scan hr)).trans (scanStep_saves hrest)
  refine ⟨sc'.saves.val, sc'.moved, hsv, (pre_run hargs hfin hp hsv ?_ hpc).1,
    fun r hr' => pre_run_reg hr' hp hpc⟩
  rw [h0s, h0m]
  exact PreInv.start _ _ _

/-- **Every state of the stub after its runtime call**, against the state right after it. -/
theorem stub_post_state (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {b scE : mach_verify.segprod.StubScan} (hrest : Relation.ReflTransGen (ScanStep p mf frame) b scE)
    (hE : scE.back = opt_verify.seg.NONE) (hc : b.called = true) (hb0 : b.loads.val = [])
    (huniq : LoadsUniq scE.loads.val)
    (hreg : ∀ x ∈ scE.loads.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val)
    (st : Nat → MState) (J : Nat) (hpc : (st 0).pc = b.i.val) (hl : Local mf.ops.val st J) :
    ∃ n, (∀ j, j ≤ J → j ≤ n → ∃ loads, loads <+: scE.loads.val ∧
        PostInv p.ri.sp.val p.ri.ctx.val (st 0) (st j) loads) ∧
      (n ≤ J → PostRun p mf frame b (st 0) scE (st n)) := by
  obtain ⟨n, h1, h2⟩ := post_track hla hnone hrest hE hc st J hpc hl
  refine ⟨n, fun j hj hjn => ?_, h2⟩
  obtain ⟨sc', m, hr, hp, hm⟩ := h1 j hj hjn
  have hld := scanStep_loads hr
  have inv : PostInv p.ri.sp.val p.ri.ctx.val (st 0) m sc'.loads.val :=
    (post_run hla hnone huniq hreg hp hld (by rw [hb0]; exact PostInv.start _ _ _) hc hpc).1
  refine ⟨sc'.loads.val, hld, ?_⟩
  rcases hm with e | ⟨k, e⟩
  · rw [e]; exact inv
  · rw [e]; exact inv.goto k

end BeamcProofs.CertCheck.SegprodGcStubTrack
