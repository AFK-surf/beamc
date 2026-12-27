import BeamcProofs.CertCheck.SegprodFold
import BeamcProofs.CertCheck.SegprodGcStubTrack
import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.RetSiteOf

/-!
# A cold stub's scan does not pass the label it jumps back to (GC-TGT, LV)

The producer's scan of a cold stub goes over labels (another stub's shared tail). Were one of them the stub's own `back`
label, the machine would be back there before the stub's restores, and the `Gc` step would claim registers it does not
have yet. No accepted function has such a stub: from `back` the walk would go over the stub's ops to its `Jmp back` and
be at `back` again, so each step of the segment would have a later one (`scan_not_back`).

`JmpBound`: a `Jmp`'s label is bound (`check_func_struct`, reason 106; `GcStubRun.jmpBound_of_codeStatic`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.StubLoop

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.ArmsReach (Plain)
open BeamcProofs.CertCheck.BarStepOnce (shapeOk stepFwd_of_shape)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach (LabelsAgree NoLabelNone)
open BeamcProofs.CertCheck.SegprodGcStubTrack (rt_of_eq)
open BeamcProofs.CertCheck.SegprodData (one_op_movRR)
open BeamcProofs.CertCheck.SegprodSound (one_op_movRI one_op_store one_op_load)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.EventTgt (rt_answer)
open BeamcProofs.Sim

/-- Every `Jmp`'s label is bound. -/
def JmpBound (ops : List beamc_core.mach.MachOp) : Prop :=
  ∀ (k : Nat) (l : U32), ops[k]? = some (.Jmp l) → ∃ j, LabelAt ops l j

/-! ## The successor of a step -/

/-- **A plain step and a `Float` have a later successor.** -/
def NextF (s : opt_verify.seg.Segment) : Prop :=
  ∀ (i : Nat) (stp : SymStep), s.steps.val[i]? = some stp → Plain stp.kind ∨ stp.kind = .Float →
    stp.next ≠ opt_verify.seg.NONE ∧ i < stp.next.val

theorem nextF_of_shape {i n : Usize} {li : U32} {ss : SymStep} {r : U8 × U32 × U32}
    (hs : opt_verify.seg.step_shape ss.kind = ok r) (h2 : shapeOk ss li i n r.1 r.2.1 r.2.2 = ok true)
    (hk : Plain ss.kind ∨ ss.kind = .Float) : ss.next ≠ opt_verify.seg.NONE ∧ i.val < ss.next.val := by
  refine ⟨?_, (stepFwd_of_shape hs h2).1 hk⟩
  have h3 : r = (2#u8, opt_verify.seg.NONE, opt_verify.seg.NONE) := by
    unfold opt_verify.seg.step_shape at hs
    revert hs
    cases hkk : ss.kind <;> simp_all [Plain] <;> intro hs <;> exact (Result.ok_injective hs).symm
  subst h3
  unfold shapeOk at h2
  rw [if_neg (by decide), if_neg (by decide)] at h2
  split at h2
  · exact BeamcProofs.RouteB.Checker.RetSiteOf.fwd_ne h2
  · cases Result.ok_injective h2

set_option maxHeartbeats 1000000 in
/-- **A plain step and a `Float` of an accepted segment have a later successor** (`check_segment`'s step loop, as
`RetSiteOf.nextOk_of_check_segment`). -/
theorem nextF_of_check_segment {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    (h : opt_verify.seg.check_segment ar s = ok true) : NextF s := by
  unfold opt_verify.seg.check_segment at h
  obtain ⟨listed, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok1, listed1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only at h
  obtain ⟨ok2, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok2 : ok2 = true := by
    by_contra hn
    have : ok2 = false := by simpa using hn
    subst this
    exact absurd (BeamcProofs.CertCheck.SegCheckSound.loop2_false h) (by simp)
  subst hok2
  unfold opt_verify.seg.check_segment_loop1 at hl
  have main : ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      (Plain stp.kind ∨ stp.kind = .Float →
          stp.next ≠ opt_verify.seg.NONE ∧ j < stp.next.val) := by
    refine loop_success
      (fun (y : Bool × Usize) => opt_verify.seg.check_segment_loop1.body ar s.steps
        (alloc.vec.Vec.len s.steps) listed1 y.1 y.2)
      (fun y => y.1 = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), j < y.2.val →
        s.steps.val[j]? = some stp → (Plain stp.kind ∨ stp.kind = .Float →
          stp.next ≠ opt_verify.seg.NONE ∧ j < stp.next.val))
      (fun b => b = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
        (Plain stp.kind ∨ stp.kind = .Float →
          stp.next ≠ opt_verify.seg.NONE ∧ j < stp.next.val))
      ?_ ?_ (ok1, 0#usize) true (fun _ j _ hj => by simp at hj) hl rfl
    · rintro ⟨okb, i⟩ y' hy hb
      try dsimp only at hy hb ⊢
      unfold opt_verify.seg.check_segment_loop1.body at hb
      by_cases hi : i < alloc.vec.Vec.len s.steps
      · rw [if_pos hi] at hb
        by_cases hok : okb = true
        · rw [if_pos hok] at hb
          obtain ⟨li, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨ss, hss, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try simp only at hb
          obtain ⟨o2, ho2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o3, ho3, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o4, ho4, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb
          simp only [ControlFlow.cont.injEq] at e
          subst e
          obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
          have hi2v : i2.val = i.val + 1 := by
            have := UScalar.add_equiv i 1#usize
            rw [hi2] at this; simp at this; omega
          intro ho4t j stp hj hjs
          simp only at ho4t hj
          subst ho4t
          rw [hi2v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hy hok j stp hj hjs
          · rw [List.getElem?_eq_getElem hlt] at hjs
            cases hjs
            have h3 : o3 = true := by
              by_contra hn; rw [if_neg hn] at ho4; exact hn (Result.ok_injective ho4)
            have h2 : o2 = true := by
              by_contra hn; rw [if_neg hn] at ho3; rw [← Result.ok_injective ho3] at h3
              exact hn h3
            subst h2
            exact nextF_of_shape hr ho2
        · rw [if_neg hok] at hb; cases Result.ok_injective hb
      · rw [if_neg hi] at hb; cases Result.ok_injective hb
    · rintro ⟨okb, i⟩ b hy hb
      try dsimp only at hy hb ⊢
      unfold opt_verify.seg.check_segment_loop1.body at hb
      by_cases hi : i < alloc.vec.Vec.len s.steps
      · rw [if_pos hi] at hb
        by_cases hok : okb = true
        · rw [if_pos hok] at hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try simp only at hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases Result.ok_injective hb
        · rw [if_neg hok] at hb
          have e := Result.ok_injective hb
          simp only [ControlFlow.done.injEq] at e
          subst e
          intro ht; exact absurd ht hok
      · rw [if_neg hi] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro ht j stp hjs
        have hjl : j < s.steps.val.length := (List.getElem?_eq_some_iff.mp hjs).1
        have : ¬ i.val < (alloc.vec.Vec.len s.steps).val := hi
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        exact hy ht j stp (by omega) hjs
  intro i stp hs
  exact main i stp hs
/-! ## The ops of a scan -/

section Ops
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}

/-- The ops of a scan the producer pushes steps for. -/
def Quiet (op : beamc_core.mach.MachOp) : Prop :=
  (∃ d s, op = .MovRR d s) ∨ (∃ d v, op = .MovRI d v) ∨ (∃ s b o, op = .Store s b o) ∨
    (∃ d b o, op = .Load d b o) ∨
    (∃ sym k, op = .CallRt sym k ∧ (sym = .Yield ∨ sym = .GcAlloc)) ∨ ∃ n, op = .GrowStack n

set_option hygiene false in
/-- Peel a `one_op` arm that hands the producer's state back. -/
macro "same_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       exact e.2.1.symm)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

variable {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {pos start : Usize} {sp sp' : I64}
  {on on' : alloc.vec.Vec U32} {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
  {r : core.result.Result mach_verify.segprod.Op U16}

theorem same_movRR {d s} (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR d s) pos sp start on first prev
    sub = ok (r, p', ar', sp', on', first', prev', sub')) : p' = p := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  same_auto

theorem same_movRI {d v} (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI d v) pos sp start on first prev
    sub = ok (r, p', ar', sp', on', first', prev', sub')) : p' = p := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  same_auto

theorem same_store {s b o} (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store s b o) pos sp start on first
    prev sub = ok (r, p', ar', sp', on', first', prev', sub')) : p' = p := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  same_auto

theorem same_load {d b o} (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load d b o) pos sp start on first
    prev sub = ok (r, p', ar', sp', on', first', prev', sub')) : p' = p := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  same_auto

/-- A label that is no cut pushes nothing, accepted or not. -/
theorem same_label {l : U32} (hc : mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label l) pos sp start on first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) : p' = p ∧ ∀ kind ws, r ≠ .Ok (.Step kind ws) := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hc] at hcc
  cases Result.ok_injective hcc
  have rest : ∀ {x : Result (core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA × I64 ×
      alloc.vec.Vec U32 × U32 × U32 × alloc.vec.Vec mach_verify.segprod.Task)},
      x = ok (r, p', ar', sp', on', first', prev', sub') →
      (x = (do
        let b ← mach_verify.segprod.has_u32 (alloc.vec.Vec.deref on) l
        if b then ok (.Err mach_verify.segprod.ERR_INTERNAL_LOOP, p, ar, sp, on, first, prev, sub)
        else do
          let on1 ← alloc.vec.Vec.push on l
          let i ← pos + 1#usize
          ok (.Ok (.Goto i), p, ar, sp, on1, first, prev, sub))) →
      p' = p ∧ ∀ kind ws, r ≠ .Ok (.Step kind ws) := by
    intro x h1 h2
    replace h1 := h2.symm.trans h1
    obtain ⟨b, -, h1⟩ := (bind_eq_ok _ _ _).mp h1
    cases b with
    | true =>
      rw [if_pos rfl] at h1
      have e := Result.ok_injective h1
      simp only [Prod.mk.injEq] at e
      exact ⟨e.2.1.symm, fun _ _ h => by rw [← e.1] at h; cases h⟩
    | false =>
      rw [if_neg Bool.false_ne_true] at h1
      obtain ⟨_, -, h1⟩ := (bind_eq_ok _ _ _).mp h1
      obtain ⟨_, -, h1⟩ := (bind_eq_ok _ _ _).mp h1
      have e := Result.ok_injective h1
      simp only [Prod.mk.injEq] at e
      exact ⟨e.2.1.symm, fun _ _ h => by rw [← e.1] at h; cases h⟩
  split at h
  · split at h
    · rename_i hcn
      exact absurd hcn (by simp)
    · exact rest h rfl
  · exact rest h rfl

/-- A jump to a label that is no cut pushes nothing, accepted or not. -/
theorem same_jmp {l : U32} (hc : mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp l) pos sp start on first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) : p' = p ∧ ∀ kind ws, r ≠ .Ok (.Step kind ws) := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨at_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun _ _ h => by rw [← e.1] at h; cases h⟩
  · obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hc] at hcc
    cases Result.ok_injective hcc
    split at h
    · rename_i hcn
      exact absurd hcn (by simp)
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact ⟨e.2.1.symm, fun _ _ h => by rw [← e.1] at h; cases h⟩

/-- A call that pushed nothing and handed no step back owns no step. -/
theorem no_origin {c : Call mf sigs atoms} (hp : c.pA = c.pB) (hr : ∀ kind ws, c.r ≠ .Ok (.Step kind ws)) {arF : XA}
    {j : Nat} {a : SymStep} (o : OriginAt c arF j a) : False := by
  cases o with
  | stepped h => exact hr _ _ h
  | inCall lo hb =>
    rw [hp] at hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

theorem skel_float {k : opt_verify.seg.StepKind} (h : skel .Float = skel k) : k = .Float := by
  cases k <;> first | rfl | cases h | simp [skel] at h

theorem skel_gc' {k : opt_verify.seg.StepKind} {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (h : skel (.Gc sp ro ke rm) = skel k) : Plain k := by
  cases k <;> first | trivial | cases h | simp [skel] at h

end Ops

/-- **A step of a quiet op's call**: a `Float` or a plain step, and the walk goes on at the next op. -/
theorem quiet_step {W : SegCalls} {ci : Usize} {j : Nat} {c : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c)
    (ne : NoErr (W.C ci)) (q : Quiet c.op) {arF : XA} {a : SymStep} (o : OriginAt c arF j a) :
    (Plain a.kind ∨ a.kind = .Float) ∧ c.exit = some (c.pos.val + 1, c.sp') := by
  have ex : ∀ {kind ws}, c.r = .Ok (.Step kind ws) → c.exit = some (c.pos.val + 1, c.sp') := by
    intro kind ws h
    unfold Call.exit
    rw [h]
  have e := c.eq
  -- the ops that push nothing themselves
  have mov : c.pA = c.pB → (∀ kind ws, c.r = .Ok (.Step kind ws) → kind = .Float) →
      (Plain a.kind ∨ a.kind = .Float) ∧ c.exit = some (c.pos.val + 1, c.sp') := by
    intro hp hk
    cases o with
    | stepped hr _ same _ =>
      have h := same.1
      have hk' := hk _ _ hr
      subst hk'
      exact ⟨.inr (skel_float h), ex hr⟩
    | inCall lo hb =>
      rw [hp] at hb
      have := (List.getElem?_eq_some_iff.mp hb).1
      omega
  -- the runtime calls
  have rt : ∀ {sp : U32} {roots kept : alloc.vec.Vec opt_verify.seg.Loc} {rm : U32}
      {ws : alloc.vec.Vec opt_verify.seg.Write}, c.r = .Ok (.Step (.Gc sp roots kept rm) ws) →
      (∃ keep, mach_verify.segprod.push_rt_clobbers c.pB c.first c.prev keep =
        ok (.Ok (), c.pA, c.first', c.prev')) →
      (Plain a.kind ∨ a.kind = .Float) ∧ c.exit = some (c.pos.val + 1, c.sp') := by
    rintro sp roots kept rm ws hr ⟨keep, h⟩
    refine ⟨?_, ex hr⟩
    cases o with
    | stepped hr' _ same _ =>
      rw [hr] at hr'
      cases hr'
      exact .inl (skel_gc' same.1)
    | @inCall lo b hb same _ =>
      obtain ⟨hv, -, stp, hs, hk⟩ := BeamcProofs.RouteB.E2.push_rt_clobbers_ok h
      have hl := BeamcProofs.RouteB.Checker.OpenTgtOf.push_rt_clobbers_len h
      have hj := (List.getElem?_eq_some_iff.mp hb).1
      rw [hv, show c.pB.steps.val.length = j by omega, hb] at hs
      cases hs
      have h := same.1
      rw [hk] at h
      exact .inr (skel_float h)
  have ok : ((∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n) → ¬ BeamcProofs.RouteB.E2.ResOp c.op →
      ∃ kind ws, c.r = .Ok (.Step kind ws) := by
    intro ops nr
    rcases rt_answer hc ne ops with h | ⟨-, ho⟩
    · exact h
    · exact absurd ho nr
  rcases q with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨sym, k, h, hs⟩ | ⟨n, h⟩
  · rw [h] at e
    refine mov (same_movRR e) fun kind ws hr => ?_
    rw [hr] at e
    obtain ⟨-, -, -, -, hk, -⟩ := one_op_movRR e
    exact hk
  · rw [h] at e
    refine mov (same_movRI e) fun kind ws hr => ?_
    rw [hr] at e
    obtain ⟨-, -, -, -, hk, -⟩ := one_op_movRI e
    exact hk
  · rw [h] at e
    refine mov (same_store e) fun kind ws hr => ?_
    rw [hr] at e
    obtain ⟨-, -, -, -, -, hk, -⟩ := one_op_store e
    exact hk
  · rw [h] at e
    refine mov (same_load e) fun kind ws hr => ?_
    rw [hr] at e
    obtain ⟨-, -, -, -, -, -, -, -, -, hk, -⟩ := one_op_load e
    exact hk
  · obtain ⟨kind, ws, hr⟩ := ok (.inl ⟨sym, k, h, by rcases hs with rfl | rfl <;> nofun⟩)
      fun ho => by
        rw [h] at ho
        rcases hs with rfl | rfl <;> (rcases ho.callRt with h' | h' <;> cases h')
    rw [hr, h] at e
    rcases hs with rfl | rfl
    · obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_yield_pair e
      cases ho
      exact rt hr hp
    · obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_gcAlloc_pair e
      cases ho
      exact rt hr hp
  · obtain ⟨kind, ws, hr⟩ := ok (.inr (.inl ⟨n, h⟩)) fun ho => ho.ne_growStack n h
    rw [hr, h] at e
    obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_growStack_pair e
    cases ho
    exact rt hr hp

/-! ## The loop -/

section Loop
variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {frame : I64}
  {scE : mach_verify.segprod.StubScan} {B : U32}

/-- The positions of a scan's rest. -/
def InRest (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (frame : I64)
    (scE : mach_verify.segprod.StubScan) (pc : Nat) : Prop :=
  ∃ y, Relation.ReflTransGen (ScanStep p mf frame) y scE ∧ (pc = y.i.val ∨ ∃ l,
    mf.ops.val[pc]? = some (.Label l) ∧ mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE ∧ y.i.val = pc + 1)

/-- A label in the scan's rest is no cut. -/
theorem rest_cut {pB : Nat} (h : InRest p mf frame scE pB) (hB : mf.ops.val[pB]? = some (.Label B)) {B' : U32}
    (hE : mf.ops.val[scE.i.val]? = some (.Jmp B')) :
    mach_verify.segprod.cut_of p B = ok opt_verify.seg.NONE := by
  obtain ⟨y, hy, rfl | ⟨l, hl, hc, -⟩⟩ := h
  · rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨z, ⟨-, op, hop, hso⟩, -⟩
    · rw [hB] at hE
      cases hE
    · rw [hB] at hop
      cases Option.some.inj hop
      exact hso.1
  · rw [hB] at hl
    cases Option.some.inj hl
    exact hc

/-- **From a position of the scan's rest the next one is there too**, the `Jmp back` going to the rest's start. -/
theorem rest_op (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val) (bound : JmpBound mf.ops.val)
    {pB : Nat} (h : InRest p mf frame scE pB) (hB : mf.ops.val[pB]? = some (.Label B))
    (hE : mf.ops.val[scE.i.val]? = some (.Jmp B)) (hbE : scE.back = opt_verify.seg.NONE)
    (hcut : mach_verify.segprod.cut_of p B = ok opt_verify.seg.NONE) {pc : Nat} (hp : InRest p mf frame scE pc) :
    ∃ op, mf.ops.val[pc]? = some op ∧
      ((∃ l, op = .Label l ∧ mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE ∧
          InRest p mf frame scE (pc + 1)) ∨
        (∃ l, op = .Jmp l ∧ mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE ∧
          ∀ t, mach_verify.segprod.label_at p l = ok t → t ≠ mach_verify.segprod.NOPOS →
            InRest p mf frame scE t.val) ∨
        (Quiet op ∧ InRest p mf frame scE (pc + 1))) := by
  obtain ⟨y, hy, rfl | ⟨l, hl, hc, hi⟩⟩ := hp
  swap
  · exact ⟨_, hl, .inl ⟨l, rfl, hc, y, hy, .inl hi.symm⟩⟩
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨z, ⟨-, op, hop, hso⟩, hz⟩
  · exact ⟨_, hE, .inr (.inl ⟨B, rfl, hcut, fun t ht hn => by rw [← hla B t _ ht hn hB]; exact h⟩)⟩
  refine ⟨op, hop, ?_⟩
  cases op with
  | Label l =>
    obtain ⟨hc, -, hi, -⟩ := hso
    exact .inl ⟨l, rfl, hc, z, hz, .inl hi.symm⟩
  | MovRR d s =>
    obtain ⟨-, -, -, hi, -⟩ := hso
    exact .inr (.inr ⟨.inl ⟨d, s, rfl⟩, z, hz, .inl hi.symm⟩)
  | MovRI d v =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    exact .inr (.inr ⟨.inr (.inl ⟨d, v, rfl⟩), z, hz, .inl hi.symm⟩)
  | Store s b o =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    exact .inr (.inr ⟨.inr (.inr (.inl ⟨s, b, o, rfl⟩)), z, hz, .inl hi.symm⟩)
  | Load d b o =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    exact .inr (.inr ⟨.inr (.inr (.inr (.inl ⟨d, b, o, rfl⟩))), z, hz, .inl hi.symm⟩)
  | CallRt sym k =>
    obtain ⟨-, hs, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    exact .inr (.inr ⟨.inr (.inr (.inr (.inr (.inl ⟨sym, k, rfl, rt_of_eq hs⟩)))), z, hz, .inl hi.symm⟩)
  | GrowStack n =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    exact .inr (.inr ⟨.inr (.inr (.inr (.inr (.inr ⟨n, rfl⟩)))), z, hz, .inl hi.symm⟩)
  | Jmp l =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hj⟩ := hso
    obtain ⟨j, hj'⟩ := bound _ _ hop
    rcases hj with ⟨-, -, hc, t, ht, hn, hi, -, -⟩ | ⟨-, -, hb⟩
    · refine .inr (.inl ⟨l, rfl, hc, fun t' ht' _ => ?_⟩)
      rw [ht] at ht'
      cases Result.ok_injective ht'
      have e := hla l t j ht hn hj'
      subst e
      exact ⟨z, hz, .inr ⟨l, hj', hc, hi⟩⟩
    · exfalso
      have e : z.back = opt_verify.seg.NONE := by
        rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨_, h1, -⟩
        · exact hbE
        · exact h1.1
      rw [hb] at e
      subst e
      exact hnone j hj'
  | _ => exact hso.elim

variable {sigs : Slice (U32 × U32)} {atoms : Slice String} {p0 : mach_verify.segprod.Prod}

/-- **The walk's absorbed ops stay in the scan's rest.** -/
theorem rest_absorb (rp : Rest p0 p) (nxt : ∀ {pc : Nat}, InRest p mf frame scE pc →
    ∃ op, mf.ops.val[pc]? = some op ∧
      ((∃ l, op = .Label l ∧ mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE ∧
          InRest p mf frame scE (pc + 1)) ∨
        (∃ l, op = .Jmp l ∧ mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE ∧
          ∀ t, mach_verify.segprod.label_at p l = ok t → t ≠ mach_verify.segprod.NOPOS →
            InRest p mf frame scE t.val) ∨
        (Quiet op ∧ InRest p mf frame scE (pc + 1)))) {x y : Pt} (ab : Absorb mf sigs atoms p0 x y) :
    InRest p mf frame scE x.1 → InRest p mf frame scE y.1 := by
  induction ab with
  | refl _ => exact id
  | goto c hx hr np ok nc rest ih =>
    subst hx
    intro hp
    refine ih ?_
    obtain ⟨op, hop, h⟩ := nxt hp
    obtain rfl : op = c.op := Option.some.inj (hop.symm.trans c.atOp)
    have e := c.eq
    rcases h with ⟨l, ho, hc, hn⟩ | ⟨l, ho, hc, hn⟩ | ⟨q, -⟩
    · rw [hr, ho] at e
      obtain ⟨-, -, hg⟩ := BeamcProofs.RouteB.E2.one_op_label e
      rcases hg with ⟨hd, -⟩ | ⟨i, hi, hv, -⟩
      · cases hd
      · cases hi
        show InRest p mf frame scE _
        rw [hv]
        exact hn
    · rw [hr, ho] at e
      obtain ⟨-, -, hg⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
      rcases hg with ⟨hd, -⟩ | ⟨i, hi, hat, hne, -⟩
      · cases hd
      · cases hi
        refine hn _ ?_ hne
        rw [label_at_congr (ok.pb.2.labelPos.trans rp.labelPos.symm)] at hat
        exact hat
    · exfalso
      rcases goto_op c hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        rcases q with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h', -⟩ |
          ⟨_, h'⟩ <;>
        cases h.symm.trans h'

end Loop

/-- **A cold stub's scan does not pass its `back` label**, when the walk goes on from there: `pB`, in the scan's rest, is
at `Label B`, `scE` at `Jmp B`, and the call of step `j` is reached from that position. -/
theorem scan_not_back {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment}
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci)) (nx : NextF s)
    {p : mach_verify.segprod.Prod} (rp : Rest W.p0 p) (hla : LabelsAgree p W.mf.ops.val)
    (hnone : NoLabelNone W.mf.ops.val) (bound : JmpBound W.mf.ops.val) {frame : I64}
    {scE : mach_verify.segprod.StubScan} {pB : Nat} (h : InRest p W.mf frame scE pB) {B : U32}
    (hB : W.mf.ops.val[pB]? = some (.Label B)) (hE : W.mf.ops.val[scE.i.val]? = some (.Jmp B))
    (hbE : scE.back = opt_verify.seg.NONE) {j : Nat} {c : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c) {d : I64}
    (ab : Absorb W.mf W.sigs W.atoms W.p0 (pB, d) c.entry) : False := by
  have hcut := rest_cut h hB hE
  have nxt := fun {pc : Nat} (hp : InRest p W.mf frame scE pc) =>
    rest_op hla hnone bound h hB hE hbE hcut hp
  have go : ∀ (n j : Nat) (c : Call W.mf W.sigs W.atoms), s.steps.val.length - j ≤ n → W.C ci j = some c →
      InRest p W.mf frame scE c.pos.val → False := by
    intro n
    induction n with
    | zero =>
      intro j c hn hc _
      have := I.lt hc
      omega
    | succ n ih =>
      intro j c hn hc hp
      have hlt := I.lt hc
      obtain ⟨c1, h1, o, l, -⟩ := I.get j _ (List.getElem?_eq_getElem hlt)
      rw [hc] at h1
      cases h1
      obtain ⟨op, hop, hq⟩ := nxt hp
      obtain rfl : op = c.op := Option.some.inj (hop.symm.trans c.atOp)
      have pb := (I.lp j c hc).2
      have e := c.eq
      rcases hq with ⟨x, ho, hx, -⟩ | ⟨x, ho, hx, -⟩ | ⟨q, hp'⟩
      · rw [ho] at e
        rw [← cutOf_congr (pb.isCut.trans rp.isCut.symm)] at hx
        obtain ⟨h1, h2⟩ := same_label hx e
        exact no_origin h1 h2 o
      · rw [ho] at e
        rw [← cutOf_congr (pb.isCut.trans rp.isCut.symm)] at hx
        obtain ⟨h1, h2⟩ := same_jmp hx e
        exact no_origin h1 h2 o
      · obtain ⟨hk, ex⟩ := quiet_step hc ne q o
        obtain ⟨hne, fwd⟩ := nx j _ (List.getElem?_eq_getElem hlt) hk
        obtain ⟨c2, hc2, hf⟩ := l hne
        refine ih _ c2 (by omega) hc2 ?_
        rcases hf with rfl | ⟨e1, he1, ab1, -⟩
        · exact hp
        · rw [ex] at he1
          cases Option.some.inj he1
          exact rest_absorb rp nxt ab1 hp'
  exact go _ j c (Nat.le_refl _) hc (rest_absorb rp nxt ab h)

end BeamcProofs.RouteB.Checker.StubLoop
