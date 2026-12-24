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
  is at the label of another stub's shared restore tail it just jumped to (`PostRun.hop`
  counts the two steps as one); the state at the `Jmp back` is the scan's just before it;
* `stub_pre_state` / `stub_post_state`: the invariants there (`PreInv` against `st 0`, every register
  that is no argument register kept; `PostInv` against the state after the call), the scan's position
  (`pc = sc'.i`) and the op there: `PreOp` (labels, saves into this frame, argument moves) or the call
  (`CallAt`); after the call `PostOp` (labels, restores, jumps). So the stub writes memory only by
  saves into this frame and holds no frame op, call, return or division.

So the runs `segSound_gc_stub` asks for exist for every trajectory through the stub (`stub_runs`, in the shape
of its premises).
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
    ∃ n, ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val → Local mf.ops.val st J →
      (∀ j, j ≤ J → j ≤ n → ∃ sc', Relation.ReflTransGen (PreScan p mf frame) sc' a ∧
          PreRun p mf frame sc (st 0) sc' (st j)) ∧
        (n ≤ J → PreRun p mf frame sc (st 0) a (st n)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, fun st J _ _ => ⟨fun j _ hj => ⟨a, .refl, ?_⟩, fun _ => .refl⟩⟩
    obtain rfl : j = 0 := by omega
    exact .refl
  | @head sc sc1 hs hrest ih =>
    obtain ⟨n, H⟩ := ih
    refine ⟨n + 1, fun st J hpc hl => ?_⟩
    cases J with
    | zero =>
      refine ⟨fun j hj _ => ⟨sc, .head hs hrest, ?_⟩, fun h => absurd h (by omega)⟩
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
      | zero => exact ⟨sc, .head ⟨hscan, hc⟩ hrest, .refl⟩
      | succ j =>
        obtain ⟨sc', hr, hp⟩ := h1 j (by omega) (by omega)
        exact ⟨sc', hr, .step hscan hc hstep hp⟩

/-- The label a hop goes to: no cut, and the scan goes on right after it. -/
def HopAt (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (frame : Std.I64)
    (scE : mach_verify.segprod.StubScan) (k : Nat) (l : Std.U32) : Prop :=
  mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE ∧
    ∃ y, Relation.ReflTransGen (ScanStep p mf frame) y scE ∧ y.i.val = k + 1

/-- `post_track` with the label a hop is at (`HopAt`). -/
theorem post_track_hop (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {sc scE : mach_verify.segprod.StubScan} (h : Relation.ReflTransGen (ScanStep p mf frame) sc scE)
    (hE : scE.back = opt_verify.seg.NONE) :
    sc.called = true → ∃ n, ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val →
      Local mf.ops.val st J →
      (∀ j, j ≤ J → j ≤ n → ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
          PostRun p mf frame sc (st 0) sc' m ∧ (st j = m ∨ ∃ k l, st j = m.goto k ∧
            mf.ops.val[k]? = some (.Label l) ∧
              HopAt p mf frame scE k l)) ∧
        (n ≤ J → PostRun p mf frame sc (st 0) scE (st n)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _
    refine ⟨0, fun st J _ _ => ⟨fun j _ hj => ⟨scE, st 0, .refl, .refl, .inl ?_⟩, fun _ => .refl⟩⟩
    obtain rfl : j = 0 := by omega
    rfl
  | @head sc sc1 hs hrest ih =>
    intro hc
    have hb1 : sc1.back = opt_verify.seg.NONE := by
      rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨_, h1, _⟩
      · exact hE
      · exact h1.1
    have hc1 : sc1.called = true := scan_called_mono hs hc
    obtain ⟨n, H⟩ := ih hc1
    have at0 : ∀ st : Nat → MState, ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
        PostRun p mf frame sc (st 0) sc' m ∧
        (st 0 = m ∨ ∃ k l, st 0 = m.goto k ∧ mf.ops.val[k]? = some (.Label l) ∧
              HopAt p mf frame scE k l) :=
      fun st => ⟨sc, st 0, .head hs hrest, .refl, .inl rfl⟩
    obtain ⟨-, op, hop, hso⟩ := id hs
    -- an op that is no jump: one machine step
    have one : (∀ l, op ≠ .Jmp l) → ¬ CallOp op →
        (∀ m m', m.pc = sc.i.val → MachStep mf.ops.val m m' → m'.pc = sc1.i.val) →
        ∃ n, ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val → Local mf.ops.val st J →
          (∀ j, j ≤ J → j ≤ n → ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
            PostRun p mf frame sc (st 0) sc' m ∧
            (st j = m ∨ ∃ k l, st j = m.goto k ∧ mf.ops.val[k]? = some (.Label l) ∧
              HopAt p mf frame scE k l)) ∧
          (n ≤ J → PostRun p mf frame sc (st 0) scE (st n)) := by
      intro hnj hcop hpcs
      have hnj' : ∀ l, mf.ops.val[sc.i.val]? ≠ some (.Jmp l) := by
        intro l e; rw [hop] at e; exact hnj l (Option.some.inj e)
      refine ⟨n + 1, fun st J hpc hl => ?_⟩
      cases J with
      | zero =>
        refine ⟨fun j hj _ => ?_, fun h => absurd h (by omega)⟩
        obtain rfl : j = 0 := by omega
        exact at0 st
      | succ J =>
        have s1 : MachStep mf.ops.val (st 0) (st 1) :=
          hl 0 (by omega) op (by rw [hpc]; exact hop) hcop
        obtain ⟨h1, h2⟩ := H (fun i => st (i + 1)) J (hpcs _ _ hpc s1) (hl.shift 1)
        refine ⟨fun j hj hjn => ?_, fun hn => .step hs hb1 hnj' s1 (h2 (by omega))⟩
        cases j with
        | zero => exact at0 st
        | succ j =>
          obtain ⟨sc', m, hr, hp, hm⟩ := h1 j (by omega) (by omega)
          exact ⟨sc', m, hr, .step hs hb1 hnj' s1 hp, hm⟩
    cases op with
    | Label x =>
      obtain ⟨-, -, hi, -⟩ := hso
      refine one (fun l h => by cases h) (by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h) ?_
      intro m m' hm st1
      rw [step_label (by rw [hm]; exact hop) st1]
      simp [MState.adv, hm, hi]
    | Load d b o =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
      refine one (fun l h => by cases h) (by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h) ?_
      intro m m' hm st1
      rw [step_load (by rw [hm]; exact hop) st1]
      simp [MState.adv, MState.load64, MState.set, hm, hi]
    | Jmp l =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hhop⟩ := hso
      have hcop : ¬ CallOp (.Jmp l) := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
      rcases hhop with ⟨-, -, hcut, t, ht, htn, hi, -, -⟩ | ⟨-, -, hb⟩
      · refine ⟨n + 2, fun st J hpc hl => ?_⟩
        cases J with
        | zero =>
          refine ⟨fun j hj _ => ?_, fun h => absurd h (by omega)⟩
          obtain rfl : j = 0 := by omega
          exact at0 st
        | succ J =>
          have s1 : MachStep mf.ops.val (st 0) (st 1) :=
            hl 0 (by omega) _ (by rw [hpc]; exact hop) hcop
          obtain ⟨k, hk, e1⟩ := step_jmp (by rw [hpc]; exact hop) s1
          have hkt := hla l t k ht htn hk
          have at1 : ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
              PostRun p mf frame sc (st 0) sc' m ∧
              (st 1 = m ∨ ∃ k l, st 1 = m.goto k ∧ mf.ops.val[k]? = some (.Label l) ∧
              HopAt p mf frame scE k l) :=
            ⟨sc, st 0, .head hs hrest, .refl, .inr ⟨k, l, e1, hk, hcut, sc1, hrest, by rw [hkt]; exact hi⟩⟩
          cases J with
          | zero =>
            refine ⟨fun j hj _ => ?_, fun h => absurd h (by omega)⟩
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact at0 st
            · exact at1
          | succ J =>
            have hl2 : mf.ops.val[(st 1).pc]? = some (.Label l) := by
              rw [e1]; simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk
            have s2 := hl 1 (by omega) _ hl2 (by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h)
            have hpc2 : (st 2).pc = sc1.i.val := by
              rw [step_label hl2 s2, e1]
              simp [MState.adv, MState.goto, hkt, hi]
            obtain ⟨h1, h2⟩ := H (fun i => st (i + 2)) J hpc2 (hl.shift 2)
            refine ⟨fun j hj hjn => ?_, fun hn => .hop hs hb1 hop s1 s2 (h2 (by omega))⟩
            match j with
            | 0 => exact at0 st
            | 1 => exact at1
            | j + 2 =>
              obtain ⟨sc', m, hr, hp, hm⟩ := h1 j (by omega) (by omega)
              exact ⟨sc', m, hr, .hop hs hb1 hop s1 s2 hp, hm⟩
      · -- a jump back to `NONE`: the machine takes none
        rw [hb] at hb1
        subst hb1
        refine ⟨1, fun st J hpc hl => ?_⟩
        cases J with
        | zero =>
          refine ⟨fun j hj _ => ?_, fun h => absurd h (by omega)⟩
          obtain rfl : j = 0 := by omega
          exact at0 st
        | succ J =>
          exfalso
          have s1 : MachStep mf.ops.val (st 0) (st 1) :=
            hl 0 (by omega) _ (by rw [hpc]; exact hop) hcop
          obtain ⟨k, hk, -⟩ := step_jmp (by rw [hpc]; exact hop) s1
          exact hnone k hk
    | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | CallRt sym safepoint => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | GrowStack fr => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | _ => exact hso.elim

/-- **The trajectory after the call**, in lock step with the scan, to the `Jmp back`. -/
theorem post_track (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {sc scE : mach_verify.segprod.StubScan} (h : Relation.ReflTransGen (ScanStep p mf frame) sc scE)
    (hE : scE.back = opt_verify.seg.NONE) :
    sc.called = true → ∃ n, ∀ (st : Nat → MState) (J : Nat), (st 0).pc = sc.i.val →
      Local mf.ops.val st J →
      (∀ j, j ≤ J → j ≤ n → ∃ sc' m, Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
          PostRun p mf frame sc (st 0) sc' m ∧ (st j = m ∨ ∃ k l, st j = m.goto k ∧ mf.ops.val[k]? = some (.Label l))) ∧
        (n ≤ J → PostRun p mf frame sc (st 0) scE (st n)) := by
  intro hc
  obtain ⟨n, H⟩ := post_track_hop hla hnone h hE hc
  refine ⟨n, fun st J h0 hl => ⟨fun j hj hjn => ?_, (H st J h0 hl).2⟩⟩
  obtain ⟨sc', m, hr, hp, hm⟩ := (H st J h0 hl).1 j hj hjn
  exact ⟨sc', m, hr, hp, hm.imp_right fun ⟨k, l, e, hk, _⟩ => ⟨k, l, e, hk⟩⟩

/-! ## The op at each state -/

/-- An op of the stub before its call: a label, a save into this frame, an argument move. -/
def PreOp (p : mach_verify.segprod.Prod) (frame : Std.I64) (op : beamc_core.mach.MachOp) : Prop :=
  (∃ x, op = .Label x) ∨
  (∃ src off, op = .Store src p.ri.sp off ∧ 0 ≤ off.val ∧ off.val + 8 ≤ frame.val) ∨
  (∃ d s, op = .MovRR d s ∧ mach_verify.segprod.is_arg_reg p d = ok true) ∨
  ∃ d imm, op = .MovRI d imm ∧ mach_verify.segprod.is_arg_reg p d = ok true

/-- The stub's call, with the scan's safepoint `sp`: a collecting `CallRt Yield | GcAlloc` at `sp`,
or a stack growth (no safepoint). -/
def CallAt (sp : Std.U32) (collects : Bool) (op : beamc_core.mach.MachOp) : Prop :=
  (∃ sym, op = .CallRt sym sp ∧ (sym = .Yield ∨ sym = .GcAlloc) ∧ collects = true) ∨
  ((∃ fr, op = .GrowStack fr) ∧ sp = opt_verify.seg.NONE)

/-- An op of the stub after its call: a label, a restore into a register that is neither `sp` nor `ctx`,
a jump. -/
def PostOp (p : mach_verify.segprod.Prod) (op : beamc_core.mach.MachOp) : Prop :=
  (∃ x, op = .Label x) ∨
  (∃ d off, op = .Load d p.ri.sp off ∧ d.val ≠ p.ri.sp.val ∧ d.val ≠ p.ri.ctx.val) ∨ ∃ l, op = .Jmp l

theorem rt_of_eq {sym : beamc_core.mach.RtSym}
    (h : mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .Yield = ok true ∨
      mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .GcAlloc = ok true) :
    sym = .Yield ∨ sym = .GcAlloc := by
  cases sym <;> first
    | exact .inl rfl
    | exact .inr rfl
    | (exfalso
       rcases h with h | h <;> revert h <;>
         simp (config := {decide := true}) [mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq,
           read_discriminant, beamc_core.mach.RtSym.read_discriminant] <;> decide)

theorem preOp_of_scan {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y)
    (hx : x.called = false) (hy : y.called = false) :
    ∃ op, mf.ops.val[x.i.val]? = some op ∧ PreOp p frame op := by
  obtain ⟨-, op, hop, hso⟩ := hs
  refine ⟨op, hop, ?_⟩
  cases op with
  | Label l => exact .inl ⟨l, rfl⟩
  | Store src base off =>
    obtain ⟨-, rfl, h0, h8, -⟩ := hso
    exact .inr (.inl ⟨src, off, rfl, h0, h8⟩)
  | MovRR d s => obtain ⟨-, ha, -⟩ := hso; exact .inr (.inr (.inl ⟨d, s, rfl, ha⟩))
  | MovRI d imm => obtain ⟨-, ha, -⟩ := hso; exact .inr (.inr (.inr ⟨d, imm, rfl, ha⟩))
  | Load d b o => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | Jmp l => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | CallRt sym sp => obtain ⟨-, -, hcl, -⟩ := hso; rw [hy] at hcl; cases hcl
  | GrowStack fr => obtain ⟨-, hcl, -⟩ := hso; rw [hy] at hcl; cases hcl
  | _ => exact hso.elim

theorem callAt_of_scan {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y)
    (hx : x.called = false) (hy : y.called = true) :
    ∃ op, mf.ops.val[x.i.val]? = some op ∧ CallAt y.sp y.collects op := by
  obtain ⟨-, op, hop, hso⟩ := hs
  refine ⟨op, hop, ?_⟩
  cases op with
  | CallRt sym sp =>
    obtain ⟨-, hsym, -, -, hco, hsp, -⟩ := hso
    exact .inl ⟨sym, by rw [hsp], rt_of_eq hsym, hco⟩
  | GrowStack fr => obtain ⟨-, -, hsp, -⟩ := hso; exact .inr ⟨⟨fr, rfl⟩, hsp⟩
  | Label l => obtain ⟨-, keep, -⟩ := hso; rw [keep.called, hx] at hy; cases hy
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.called, hx] at hy; cases hy
  | MovRI d imm => obtain ⟨-, -, -, -, hcl, -⟩ := hso; rw [hcl, hx] at hy; cases hy
  | Store src base off => obtain ⟨-, -, -, -, -, -, hcl, -⟩ := hso; rw [hcl, hx] at hy; cases hy
  | Load d b o => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | Jmp l => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | _ => exact hso.elim

/-- Along a scan, the saves' registers are neither `sp` nor `ctx`. -/
theorem scanStep_saves_regs {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) x y)
    (hx : ∀ s ∈ x.saves.val, s.1.val ≠ p.ri.sp.val ∧ s.1.val ≠ p.ri.ctx.val) :
    ∀ s ∈ y.saves.val, s.1.val ≠ p.ri.sp.val ∧ s.1.val ≠ p.ri.ctx.val := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact scan_saves_regs hs ih

/-- The op after the call at a scan step, given that the restores so far (`y.loads`) are into registers
other than `sp` and `ctx`. -/
theorem postOp_of_scan {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y)
    (hx : x.called = true)
    (hreg : ∀ s ∈ y.loads.val, s.1.val ≠ p.ri.sp.val ∧ s.1.val ≠ p.ri.ctx.val) :
    ∃ op, mf.ops.val[x.i.val]? = some op ∧ PostOp p op := by
  obtain ⟨-, op, hop, hso⟩ := hs
  cases op with
  | Label l => exact ⟨_, hop, .inl ⟨l, rfl⟩⟩
  | Load d b o =>
    obtain ⟨-, rfl, hld, -⟩ := hso
    have h := hreg (UScalar.cast .U32 d, o) (by rw [hld]; simp)
    simp only [cast_u8_u32] at h
    exact ⟨_, hop, .inr (.inl ⟨d, o, rfl, h.1, h.2⟩)⟩
  | Jmp l => exact ⟨_, hop, .inr (.inr ⟨l, rfl⟩)⟩
  | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | CallRt sym safepoint => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | GrowStack fr => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | _ => exact hso.elim

theorem scan_sp_step {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y)
    (hx : x.called = true) : y.sp = x.sp ∧ y.collects = x.collects := by
  obtain ⟨-, op, hop, hso⟩ := hs
  cases op with
  | Label l =>
    obtain ⟨-, keep, -⟩ := hso
    exact ⟨keep.sp, keep.collects⟩
  | Load d b o =>
    obtain ⟨-, -, -, -, -, -, hco, -, -, hsp, -⟩ := hso
    exact ⟨hsp, hco⟩
  | Jmp l =>
    obtain ⟨-, -, -, -, hco, -, -, hsp, -⟩ := hso
    exact ⟨hsp, hco⟩
  | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | CallRt sym safepoint => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | GrowStack fr => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | _ => exact hso.elim

/-- The scan's safepoint does not change after the call. -/
theorem scan_sp_called {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) x y) (hx : x.called = true) :
    y.called = true ∧ y.sp = x.sp ∧ y.collects = x.collects := by
  induction h with
  | refl => exact ⟨hx, rfl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := scan_sp_step hs h1
    exact ⟨scan_called_mono hs h1, h4.trans h2, h5.trans h3⟩

theorem preScan_called {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (PreScan p mf frame) x y) (hx : x.called = false) :
    y.called = false := by
  induction h with
  | refl => exact hx
  | tail _ hs _ => exact hs.2

theorem preRun_called {x y : mach_verify.segprod.StubScan} {m m' : MState}
    (h : PreRun p mf frame x m y m') : x.called = false → y.called = false := by
  induction h with
  | refl => exact id
  | step _ hc _ _ ih => exact fun _ => ih hc

theorem postRun_called {x y : mach_verify.segprod.StubScan} {m m' : MState}
    (h : PostRun p mf frame x m y m') : x.called = true → y.called = true := by
  induction h with
  | refl => exact id
  | step hs _ _ _ _ ih => exact fun hx => ih (scan_called_mono hs hx)
  | hop hs _ _ _ _ _ ih => exact fun hx => ih (scan_called_mono hs hx)

/-- **Every state of the stub up to its runtime call** (the scan's step `a → b`), against the state
at its first op: the saves' invariant, the registers kept, the scan's position and the op there. At
the scan's call position (`n`) the op is the call; a collecting stub's safepoint is `scE.sp`
(`jcc_stub_gc`: not `NONE`, which is `NO_SAFEPOINT`, and in range). -/
theorem stub_pre_state (hargs : ArgsApart p) {sc0 a b scE : mach_verify.segprod.StubScan}
    (h0s : sc0.saves.val = []) (h0m : sc0.moved = false) (h0c : sc0.called = false)
    (hpre : Relation.ReflTransGen (PreScan p mf frame) sc0 a)
    (hab : ScanStep p mf frame a b) (hb : b.called = true)
    (hrest : Relation.ReflTransGen (ScanStep p mf frame) b scE) (hfin : SavesApart scE.saves)
    (st : Nat → MState) (J : Nat) (hpc : (st 0).pc = sc0.i.val) (hl : Local mf.ops.val st J) :
    ∃ n, (∀ j, j ≤ J → j ≤ n → ∃ sc' op,
        Relation.ReflTransGen (PreScan p mf frame) sc' a ∧ (st j).pc = sc'.i.val ∧
        mf.ops.val[(st j).pc]? = some op ∧ (PreOp p frame op ∨ CallAt scE.sp scE.collects op) ∧
        sc'.saves.val <+: scE.saves.val ∧
        PreInv p.ri.sp.val p.ri.ctx.val (st 0) (st j) sc'.saves.val sc'.moved ∧
        ∀ r : Nat, (∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r) →
          (st j).regs r = (st 0).regs r) ∧
      (n ≤ J → PreRun p mf frame sc0 (st 0) a (st n) ∧ (st n).pc = a.i.val ∧
        ∃ op, mf.ops.val[(st n).pc]? = some op ∧ CallAt scE.sp scE.collects op) := by
  obtain ⟨n, H⟩ := pre_track hpre
  obtain ⟨h1, h2⟩ := H st J hpc hl
  have hrest' : Relation.ReflTransGen (ScanStep p mf frame) a scE := .head hab hrest
  have hcall : ∃ op, mf.ops.val[a.i.val]? = some op ∧ CallAt scE.sp scE.collects op := by
    obtain ⟨-, e1, e2⟩ := scan_sp_called hrest hb
    rw [e1, e2]
    exact callAt_of_scan hab (preScan_called hpre h0c) hb
  have inv0 : PreInv p.ri.sp.val p.ri.ctx.val (st 0) (st 0) sc0.saves.val sc0.moved := by
    rw [h0s, h0m]; exact PreInv.start _ _ _
  refine ⟨n, fun j hj hjn => ?_, fun hn => ?_⟩
  · obtain ⟨sc', hr, hp⟩ := h1 j hj hjn
    have hsv := (scanStep_saves (preScan_scan hr)).trans (scanStep_saves hrest')
    obtain ⟨inv, hpcj⟩ := pre_run hargs hfin hp hsv inv0 hpc
    have hopj : ∃ op, mf.ops.val[sc'.i.val]? = some op ∧
        (PreOp p frame op ∨ CallAt scE.sp scE.collects op) := by
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
      · obtain ⟨op, h3, h4⟩ := hcall; exact ⟨op, h3, .inr h4⟩
      · obtain ⟨op, h3, h4⟩ := preOp_of_scan hx.1 (preRun_called hp h0c) hx.2
        exact ⟨op, h3, .inl h4⟩
    obtain ⟨op, h3, h4⟩ := hopj
    exact ⟨sc', op, hr, hpcj, by rw [hpcj]; exact h3, h4, hsv, inv, fun r hr' => pre_run_reg hr' hp hpc⟩
  · have hp := h2 hn
    have hpcn := (pre_run hargs hfin hp (scanStep_saves hrest') inv0 hpc).2
    refine ⟨hp, hpcn, ?_⟩
    rw [hpcn]; exact hcall

/-- **Every state of the stub after its runtime call**, against the state right after it: the
restores' invariant and the op there. The state is at the scan's position, or at the label of the
shared restore tail it just jumped to. At the scan's end (`n`) the op is `Jmp back`. -/
theorem stub_post_state (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {b scE : mach_verify.segprod.StubScan} (hrest : Relation.ReflTransGen (ScanStep p mf frame) b scE)
    (hE : scE.back = opt_verify.seg.NONE) {back : Std.U32}
    (hback : mf.ops.val[scE.i.val]? = some (.Jmp back))
    (hc : b.called = true) (hb0 : b.loads.val = [])
    (huniq : LoadsUniq scE.loads.val)
    (hreg : ∀ x ∈ scE.loads.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val)
    (st : Nat → MState) (J : Nat) (hpc : (st 0).pc = b.i.val) (hl : Local mf.ops.val st J) :
    ∃ n, (∀ j, j ≤ J → j ≤ n → ∃ sc' op,
        Relation.ReflTransGen (ScanStep p mf frame) sc' scE ∧
        mf.ops.val[(st j).pc]? = some op ∧ PostOp p op ∧
        ((st j).pc = sc'.i.val ∨ ∃ l, op = .Label l) ∧
        sc'.loads.val <+: scE.loads.val ∧
        PostInv p.ri.sp.val p.ri.ctx.val (st 0) (st j) sc'.loads.val) ∧
      (n ≤ J → PostRun p mf frame b (st 0) scE (st n) ∧ (st n).pc = scE.i.val) := by
  obtain ⟨n, H⟩ := post_track hla hnone hrest hE hc
  obtain ⟨h1, h2⟩ := H st J hpc hl
  have inv0 : PostInv p.ri.sp.val p.ri.ctx.val (st 0) (st 0) b.loads.val := by
    rw [hb0]; exact PostInv.start _ _ _
  refine ⟨n, fun j hj hjn => ?_, fun hn => ⟨h2 hn, ?_⟩⟩
  · obtain ⟨sc', m, hr, hp, hm⟩ := h1 j hj hjn
    have hld := scanStep_loads hr
    obtain ⟨inv, hpcm⟩ := post_run hla hnone huniq hreg hp hld inv0 hc hpc
    rcases hm with e | ⟨k, l, e, hk⟩
    · have hopj : ∃ op, mf.ops.val[sc'.i.val]? = some op ∧ PostOp p op := by
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx⟩
        · exact ⟨_, hback, .inr (.inr ⟨back, rfl⟩)⟩
        · refine postOp_of_scan hx.1 (postRun_called hp hc) fun s hs => hreg s ?_
          exact (scanStep_loads hx.2).subset hs
      obtain ⟨op, h3, h4⟩ := hopj
      rw [e]
      exact ⟨sc', op, hr, by rw [hpcm]; exact h3, h4, .inl hpcm, hld, inv⟩
    · rw [e]
      exact ⟨sc', _, hr, hk, .inl ⟨l, rfl⟩, .inr ⟨l, rfl⟩, hld, inv.goto k⟩
  · exact (post_run hla hnone huniq hreg (h2 hn) (List.prefix_refl _) inv0 hc hpc).2

/-! ## A cold stub's branch comes to the label the stub jumps back to -/

/-- After the call the machine is at the scan's position. -/
theorem postRun_pc (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val) {x y : mach_verify.segprod.StubScan}
    {m m' : MState} (h : PostRun p mf frame x m y m') :
    x.called = true → m.pc = x.i.val → m'.pc = y.i.val := by
  induction h with
  | refl => exact fun _ h => h
  | @step sc sc1 _ m m1 _ hs hb hnj st1 _ ih =>
    intro hc hpc
    refine ih (scan_called_mono hs hc) ?_
    obtain ⟨-, op, hop, hso⟩ := hs
    cases op with
    | Label l =>
      obtain ⟨-, -, hi, -⟩ := hso
      rw [step_label (by rw [hpc]; exact hop) st1]
      simp [MState.adv, hpc, hi]
    | Load d b o =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
      rw [step_load (by rw [hpc]; exact hop) st1]
      simp [MState.adv, MState.load64, MState.set, hpc, hi]
    | Jmp l => exact absurd hop (hnj l)
    | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | CallRt sym safepoint => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | GrowStack fr => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
    | _ => exact hso.elim
  | @hop sc sc1 _ m m1 m2 _ l hs hb hj st1 st2 _ ih =>
    intro hc hpc
    refine ih (scan_called_mono hs hc) ?_
    obtain ⟨-, op, hop, hso⟩ := hs
    rw [hj] at hop
    cases Option.some.inj hop
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hhop⟩ := hso
    obtain ⟨k, hk, e1⟩ := step_jmp (by rw [hpc]; exact hj) st1
    have hl2 : mf.ops.val[m1.pc]? = some (.Label l) := by
      rw [e1]; simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk
    rcases hhop with ⟨-, -, -, t, ht, htn, hi, -, -⟩ | ⟨-, -, hbk⟩
    · rw [step_label hl2 st2, e1]
      simp [MState.adv, MState.goto, hla l t k ht htn hk, hi]
    · rw [hbk] at hb; subst hb
      exact absurd hk (hnone k)

/-- Before the call too. -/
theorem preRun_pc {x y : mach_verify.segprod.StubScan} {m m' : MState}
    (h : PreRun p mf frame x m y m') : m.pc = x.i.val → m'.pc = y.i.val := by
  induction h with
  | refl => exact id
  | step hs hc st1 _ ih =>
    intro hpc
    exact ih (pre_step_reg (r := 256) (fun d _ e => by
      have := d.hBounds
      simp only [UScalarTy.numBits] at this
      omega) hs hc hpc st1).2

/-- The scan goes on right after its call. -/
theorem callAt_next {x y : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame x y)
    (hx : x.called = false) (hy : y.called = true) : y.i.val = x.i.val + 1 := by
  obtain ⟨-, op, hop, hso⟩ := hs
  cases op with
  | CallRt sym sp => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso; exact hi
  | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso; exact hi
  | Label l => obtain ⟨-, keep, -⟩ := hso; rw [keep.called, hx] at hy; cases hy
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.called, hx] at hy; cases hy
  | MovRI d imm => obtain ⟨-, -, -, -, hcl, -⟩ := hso; rw [hcl, hx] at hy; cases hy
  | Store src base off => obtain ⟨-, -, -, -, -, -, hcl, -⟩ := hso; rw [hcl, hx] at hy; cases hy
  | Load d b o => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | Jmp l => obtain ⟨hcl, -⟩ := hso; rw [hx] at hcl; cases hcl
  | _ => exact hso.elim

/-- A scan past its call, split there. -/
theorem scan_split_call {i0 : Std.Usize} {y : mach_verify.segprod.StubScan}
    (hy : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) y) : y.called = true →
    ∃ a b, Relation.ReflTransGen (PreScan p mf frame) (scan0 i0) a ∧ ScanStep p mf frame a b ∧
      a.called = false ∧ b.called = true ∧ Relation.ReflTransGen (ScanStep p mf frame) b y := by
  induction hy with
  | refl => intro hc; exact absurd hc (by simp [scan0])
  | @tail x y hx hxy ih =>
    intro hc
    cases hxc : x.called with
    | true =>
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := ih hxc
      exact ⟨a, b, h1, h2, h3, h4, h5.tail hxy⟩
    | false => exact ⟨x, y, scan_pre_of_uncalled hx hxc, hxy, hxc, hc, .refl⟩

/-- **An accepted scan, split**: the ops before the call, the call, the ops after it, and its last
op `Jmp back`. -/
theorem scan_split {i0 : Std.Usize} {sc : mach_verify.segprod.StubScan} {back : Std.U32}
    (h : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) sc) (hback : sc.back = back)
    (hbn : back ≠ opt_verify.seg.NONE) :
    ∃ a b scE, Relation.ReflTransGen (PreScan p mf frame) (scan0 i0) a ∧ ScanStep p mf frame a b ∧
      a.called = false ∧ b.called = true ∧ Relation.ReflTransGen (ScanStep p mf frame) b scE ∧
      scE.back = opt_verify.seg.NONE ∧ mf.ops.val[scE.i.val]? = some (.Jmp back) ∧
      Relation.ReflTransGen (ScanStep p mf frame) scE sc := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨scE, hE, hs⟩
  · rw [e] at hback; exact absurd hback.symm hbn
  obtain ⟨hEb, op, hop, hso⟩ := id hs
  -- the last step sets `back`, so it is `Jmp back`, after the call
  have hj : op = .Jmp back ∧ scE.called = true := by
    cases op with
    | Jmp l =>
      obtain ⟨hcl, -, -, -, -, -, -, -, -, -, hh⟩ := hso
      rcases hh with ⟨-, -, -, _, -, -, -, -, hb⟩ | ⟨-, -, hb⟩
      · rw [hb, hEb] at hback; exact absurd hback.symm hbn
      · rw [← hback, hb]; exact ⟨rfl, hcl⟩
    | Label l => obtain ⟨-, keep, -⟩ := hso; rw [keep.back, hEb] at hback; exact absurd hback.symm hbn
    | MovRR d s =>
      obtain ⟨-, -, keep, -⟩ := hso; rw [keep.back, hEb] at hback; exact absurd hback.symm hbn
    | MovRI d imm =>
      obtain ⟨-, -, -, -, -, -, -, -, hb, -⟩ := hso; rw [hb, hEb] at hback
      exact absurd hback.symm hbn
    | Store src base off =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := hso; rw [hb, hEb] at hback
      exact absurd hback.symm hbn
    | Load d b o =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hb, -⟩ := hso; rw [hb, hEb] at hback
      exact absurd hback.symm hbn
    | CallRt sym sp =>
      obtain ⟨-, -, -, -, -, -, -, -, -, hb, -⟩ := hso; rw [hb, hEb] at hback
      exact absurd hback.symm hbn
    | GrowStack fr =>
      obtain ⟨-, -, -, -, -, -, -, -, hb, -⟩ := hso; rw [hb, hEb] at hback
      exact absurd hback.symm hbn
    | _ => exact hso.elim
  obtain ⟨rfl, hEc⟩ := hj
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := scan_split_call hE hEc
  exact ⟨a, b, scE, h1, h2, h3, h4, h5, hEb, hop, .single hs⟩

theorem label_at_of_get {l : Std.U32} {pos0 : Std.Usize}
    (h : p.label_pos.val[l.val]? = some pos0) : mach_verify.segprod.label_at p l = ok pos0 := by
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp h
  have hc : (UScalar.cast .Usize l : Std.Usize).val = l.val := BeamcProofs.Ssa.cast_usize l
  have hlt' : (UScalar.cast .Usize l : Std.Usize).val < p.label_pos.val.length := by rw [hc]; exact hlt
  unfold mach_verify.segprod.label_at
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize l, rfl, ?_⟩
  dsimp only
  rw [if_pos (show (UScalar.cast .Usize l : Std.Usize) < alloc.vec.Vec.len p.label_pos by
    simpa [alloc.vec.Vec.len] using hlt')]
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize l, rfl, ?_⟩
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : p.label_pos[(UScalar.cast .Usize l : Std.Usize).val]? = some pos0 := by
    show p.label_pos.val[(UScalar.cast .Usize l : Std.Usize).val]? = some pos0
    rw [hc]; exact h
  rw [e]

/-- An op of a cold stub: before its call, its call (a collecting `CallRt Yield | GcAlloc`, or a stack
growth), or after it. -/
def StubOp (p : mach_verify.segprod.Prod) (op : beamc_core.mach.MachOp) : Prop :=
  (∃ frame, PreOp p frame op) ∨ (∃ sp c, CallAt sp c op) ∨ PostOp p op

/-- No op of a cold stub is a `Jcc`: a state inside one is at no stub's branch. -/
theorem StubOp.not_jcc {op : beamc_core.mach.MachOp} (h : StubOp p op) (c l) : op ≠ .Jcc c l := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h
  · rcases h with ⟨_, h, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ <;> cases h

/-- The trajectory steps over the runtime call to the op after it. -/
def Resumes (ops : List beamc_core.mach.MachOp) (st : Nat → MState) (J : Nat) : Prop :=
  ∀ i, i < J → ∀ op, ops[(st i).pc]? = some op → CallOp op → (st (i + 1)).pc = (st i).pc + 1

/-- **The runs `segSound_gc_stub` asks for**, from any trajectory through the stub: `st 0` is at the op the
scan starts at (`ScanAt`: after the stub's label), each op but the call takes the machine's own step
(`Local`) and the call resumes at the next op (`Resumes`). The scan splits at its call `a → b`, at step
`K`; before it the machine runs in lock step with the scan (`PreRun`), after it to the `Jmp back` at step
`N` (`PostRun`). `K` and `N` are the stub's own. -/
theorem stub_runs (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val) {i0 : Std.Usize}
    {scE : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) scE)
    (hE : scE.back = opt_verify.seg.NONE) (hc : scE.called = true) :
    ∃ a b K N, K < N ∧ ScanStep p mf frame a b ∧ b.called = true ∧
      ∀ (st : Nat → MState) (J : Nat), (st 0).pc = i0.val → Local mf.ops.val st J →
        Resumes mf.ops.val st J → N ≤ J →
        PreRun p mf frame (scan0 i0) (st 0) a (st K) ∧
        (∃ op, mf.ops.val[(st K).pc]? = some op ∧ CallAt scE.sp scE.collects op) ∧
        (st (K + 1)).pc = b.i.val ∧ PostRun p mf frame b (st (K + 1)) scE (st N) := by
  obtain ⟨a, b, hpre, hab, ha, hb, hrest⟩ := scan_split_call h hc
  obtain ⟨-, hsp, hcol⟩ := scan_sp_called hrest hb
  obtain ⟨n1, H1⟩ := pre_track hpre
  obtain ⟨n2, H2⟩ := post_track hla hnone hrest hE hb
  obtain ⟨cop, hcop, hcall⟩ := callAt_of_scan hab ha hb
  have hcC : CallOp cop := by
    rcases hcall with ⟨sym, rfl, -⟩ | ⟨⟨fr, rfl⟩, -⟩
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, rfl⟩
  refine ⟨a, b, n1, n2 + (n1 + 1), by omega, hab, hb, fun st J h0 hl hres hJ => ?_⟩
  have p1 := (H1 st J h0 hl).2 (by omega)
  have hpc : (st n1).pc = a.i.val := preRun_pc p1 h0
  have hop : mf.ops.val[(st n1).pc]? = some cop := by rw [hpc]; exact hcop
  have hpb : (st (n1 + 1)).pc = b.i.val := by
    rw [hres n1 (by omega) cop hop hcC, hpc, callAt_next hab ha hb]
  have p2 := (H2 (fun i => st (i + (n1 + 1))) (J - (n1 + 1))
    (by show (st (0 + (n1 + 1))).pc = _; rw [Nat.zero_add]; exact hpb) (hl.shift (n1 + 1))).2 (by omega)
  have e0 : 0 + (n1 + 1) = n1 + 1 := Nat.zero_add _
  simp only [e0] at p2
  exact ⟨p1, ⟨cop, hop, by rw [hsp, hcol]; exact hcall⟩, hpb, p2⟩

/-- **The branch to a cold stub, taken**: from the stub's label, after `N` steps (`N` the stub's own
length, the same for every trajectory) the machine is at the label the stub jumps back to, and every
state before is at one of the stub's ops. The trajectory may stop anywhere (`J`). -/
theorem stub_comes_back (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) :
    ∃ N, ∀ (st : Nat → MState) (J : Nat), mf.ops.val[(st 0).pc]? = some (.Label l) →
      Local mf.ops.val st J → Resumes mf.ops.val st J →
      (∀ j, j ≤ J → j < N → ∃ op, mf.ops.val[(st j).pc]? = some op ∧ StubOp p op) ∧
      (N ≤ J → mf.ops.val[(st N).pc]? = some (.Label stub.back)) := by
  obtain ⟨pos0, hpos, hnp, frame, -, -, i0, sc, hi0, hrun, -, hback, hbn, -, -, -, -, -, -, hls, -⟩ :=
    stub_at_spec hst
  -- split the scan at its call and at its last jump
  obtain ⟨a, b, scE, hpre, hab, ha, hb, hrest, hE, hjmp, hEsc⟩ := scan_split hrun hback hbn
  -- every restore is a save, and no save is of `sp` or `ctx`
  have hreg : ∀ s ∈ scE.loads.val, s.1.val ≠ p.ri.sp.val ∧ s.1.val ≠ p.ri.ctx.val := fun s hs =>
    scanStep_saves_regs hrun (fun _ h => absurd h (by simp [scan0, alloc.vec.Vec.new])) s
      (hls s ((scanStep_loads hEsc).subset hs))
  obtain ⟨n1, H1⟩ := pre_track hpre
  have hEc := (scan_sp_called hrest hb).1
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
  refine ⟨n1 + n2 + 3, fun st J h0 hl hres => ?_⟩
  have hk0 := hla l pos0 (st 0).pc hlab hnp h0
  -- the state after the label
  have p1 : 1 ≤ J → (st 1).pc = i0.val := by
    intro hJ
    rw [step_label h0 (hl 0 (by omega) _ h0 (ncL l))]
    simp [MState.adv, hk0, hi0v]
  have T1 := fun hJ : 1 ≤ J => H1 (fun i => st (i + 1)) (J - 1) (p1 hJ) (hl.shift 1)
  -- the state at the call
  have pcall : 1 + n1 ≤ J → (st (1 + n1)).pc = a.i.val := by
    intro hJ
    have h := (T1 (by omega)).2 (by omega)
    have e : (st (n1 + 1)).pc = a.i.val := preRun_pc h (p1 (by omega))
    rwa [Nat.add_comm n1 1] at e
  -- the state after it
  have p2 : n1 + 2 ≤ J → (st (n1 + 2)).pc = b.i.val := by
    intro hJ
    have h1 := pcall (by omega)
    have h2 := hres (1 + n1) (by omega) cop (by rw [h1]; exact hcop) hcC
    rw [show 1 + n1 + 1 = n1 + 2 by omega] at h2
    rw [h2, h1, hbi]
  have T2 := fun hJ : n1 + 2 ≤ J =>
    H2 (fun i => st (i + (n1 + 2))) (J - (n1 + 2)) (by show (st (0 + (n1 + 2))).pc = _; rw [Nat.zero_add]; exact p2 hJ) (hl.shift (n1 + 2))
  constructor
  · intro j hj hjN
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨_, h0, .inl ⟨frame, .inl ⟨l, rfl⟩⟩⟩
    rcases Nat.lt_or_ge j (n1 + 2) with hlt | hge
    · obtain ⟨sc', hr, hp⟩ := (T1 (by omega)).1 (j - 1) (by omega) (by omega)
      have hpc : (st j).pc = sc'.i.val := by
        have e : (st (j - 1 + 1)).pc = sc'.i.val := preRun_pc hp (p1 (by omega))
        rwa [show j - 1 + 1 = j by omega] at e
      rw [hpc]
      rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
      · exact ⟨cop, hcop, .inr (.inl ⟨_, _, hcall⟩)⟩
      · obtain ⟨op, h3, h4⟩ := preOp_of_scan hx.1 (preRun_called hp rfl) hx.2
        exact ⟨op, h3, .inl ⟨frame, h4⟩⟩
    · obtain ⟨sc', m, hr, hp, hm⟩ := (T2 (by omega)).1 (j - (n1 + 2)) (by omega) (by omega)
      replace hm : st j = m ∨ ∃ k l, st j = m.goto k ∧ mf.ops.val[k]? = some (.Label l) := by
        have := hm
        rwa [show j - (n1 + 2) + (n1 + 2) = j by omega] at this
      have b0 : (st (0 + (n1 + 2))).pc = b.i.val := by rw [Nat.zero_add]; exact p2 (by omega)
      have hpcm := postRun_pc hla hnone hp hb b0
      rcases hm with e | ⟨k, x, e, hk⟩
      · rw [e, hpcm]
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx⟩
        · exact ⟨_, hjmp, .inr (.inr (.inr (.inr ⟨_, rfl⟩)))⟩
        · obtain ⟨op, h3, h4⟩ := postOp_of_scan hx.1 (postRun_called hp hb)
            fun s hs => hreg s ((scanStep_loads hx.2).subset hs)
          exact ⟨op, h3, .inr (.inr h4)⟩
      · rw [e]; exact ⟨_, hk, .inr (.inr (.inl ⟨x, rfl⟩))⟩
  · intro hN
    have h := (T2 (by omega)).2 (by omega)
    have b0 : (st (0 + (n1 + 2))).pc = b.i.val := by rw [Nat.zero_add]; exact p2 (by omega)
    have hpc : (st (n2 + (n1 + 2))).pc = scE.i.val := postRun_pc hla hnone h hb b0
    rw [show n2 + (n1 + 2) = n1 + n2 + 2 by omega] at hpc
    have hj : mf.ops.val[(st (n1 + n2 + 2)).pc]? = some (.Jmp stub.back) := by rw [hpc]; exact hjmp
    obtain ⟨k, hk, e⟩ := step_jmp hj (hl (n1 + n2 + 2) (by omega) _ hj (ncJ _))
    rw [show n1 + n2 + 3 = n1 + n2 + 2 + 1 by omega, e]
    simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk

/-- **The branch to a cold stub, not taken** (`jcc_stub_gc`'s output fact, #2076: the next op is
`Label back` or `Jmp back`): the machine is at the label at once, or after one jump. -/
theorem fall_comes_back {back : Std.U32} {pos : Nat} (st : Nat → MState)
    (hf : mf.ops.val[pos + 1]? = some (.Label back) ∨ mf.ops.val[pos + 1]? = some (.Jmp back))
    (h0 : (st 0).pc = pos + 1) (hl : Local mf.ops.val st 1) :
    mf.ops.val[(st 0).pc]? = some (.Label back) ∨
      (mf.ops.val[(st 0).pc]? = some (.Jmp back) ∧ mf.ops.val[(st 1).pc]? = some (.Label back)) := by
  rw [h0]
  refine hf.imp id fun h => ⟨h, ?_⟩
  have hj : mf.ops.val[(st 0).pc]? = some (.Jmp back) := by rw [h0]; exact h
  obtain ⟨k, hk, e⟩ := step_jmp hj
    (hl 0 (by omega) _ hj (by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h))
  rw [e]; simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk

end BeamcProofs.CertCheck.SegprodGcStubTrack
