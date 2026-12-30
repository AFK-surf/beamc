import BeamcCore.CertCheck.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.CertCheck.LeafDecode

/-! # BAR-NC-KEEP, the checker's register-role checks

What `check_mach`'s fail-closed register-role checks (`certcheck_mach.rs`) give when they pass,
read off `= ok true` (no termination needed):
* `reg_leaves_ok_sound`: every register read leaf `Opaque(OPQ_IN_REG + r, NONE, NONE)` of the final
  arena names a register `r` of `roles` (with `RegsIn`'s walk induction: a register the walk holds a
  node for is a register role);
* `seg_writes_ok_sound`: every register a segment step writes is of `roles`;
* `contract_regs_ok_sound`: every register a cut contract names is of `roles`. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RegRoles

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)

abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node

theorem sidx {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem add1 {i j : Std.Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize; rw [h] at e; simpa using e.2.1

theorem sub32 {a b c : Std.U32} (h : a - b = ok c) : c.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this
  simp at this
  omega

theorem add32 {a b c : Std.U32} (h : a + b = ok c) : c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b; rw [h] at e; simpa using e.2.1

/-! ## The membership search (`found |= roles[j] == r`) -/

theorem find_body {roles : Slice Std.U32} {r : Std.U32} {f : Bool} {j : Std.Usize}
    {y' : Bool × Std.Usize} (inv : f = true → r ∈ roles.val)
    (h : certcheck_mach.reg_leaves_ok_loop0_loop0.body roles r f j = ok (cont y')) :
    y'.1 = true → r ∈ roles.val := by
  unfold certcheck_mach.reg_leaves_ok_loop0_loop0.body at h
  by_cases hc : j < Slice.len roles
  · rw [if_pos hc] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨j1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    intro ht
    by_cases hx : i1 = r
    · obtain ⟨hlt, he⟩ := sidx hi1
      rw [← hx, he]
      exact List.getElem_mem hlt
    · rw [if_neg hx] at hf1
      cases Result.ok_injective hf1
      exact inv ht
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem find_done {roles : Slice Std.U32} {r : Std.U32} {f : Bool} {j : Std.Usize} {b : Bool}
    (inv : f = true → r ∈ roles.val)
    (h : certcheck_mach.reg_leaves_ok_loop0_loop0.body roles r f j = ok (done b)) :
    b = true → r ∈ roles.val := by
  unfold certcheck_mach.reg_leaves_ok_loop0_loop0.body at h
  by_cases hc : j < Slice.len roles
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    subst e
    exact inv

/-- The search from `false`: found only of a member. -/
theorem find_loop {roles : Slice Std.U32} {r : Std.U32} {b : Bool}
    (h : certcheck_mach.reg_leaves_ok_loop0_loop0 roles r false 0#usize = ok b) :
    b = true → r ∈ roles.val := by
  unfold certcheck_mach.reg_leaves_ok_loop0_loop0 at h
  refine loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.reg_leaves_ok_loop0_loop0.body roles r y.1 y.2)
    (fun y => y.1 = true → r ∈ roles.val) (fun b => b = true → r ∈ roles.val)
    ?_ ?_ (false, 0#usize) b (fun hf => by cases hf) h
  · intro y y' hy hb
    exact find_body hy hb
  · intro y b' hy hb
    exact find_done hy hb

/-- `seg_writes_ok`'s search is `reg_leaves_ok`'s. -/
theorem find_seg_eq :
    certcheck_mach.seg_writes_ok_loop0_loop0_loop0_loop0 = certcheck_mach.reg_leaves_ok_loop0_loop0 := by
  funext roles r f k
  unfold certcheck_mach.seg_writes_ok_loop0_loop0_loop0_loop0 certcheck_mach.reg_leaves_ok_loop0_loop0
    certcheck_mach.seg_writes_ok_loop0_loop0_loop0_loop0.body
    certcheck_mach.reg_leaves_ok_loop0_loop0.body
  rfl

/-! ## `reg_leaves_ok` -/

/-- A node that is a register read leaf `Opaque(OPQ_IN_REG + r, NONE, NONE)` names a register of
`roles`. -/
def LeafOk (roles : Slice Std.U32) (n : Node) : Prop :=
  ∀ c, n = .Opaque c ssa_sym.sym.NONE ssa_sym.sym.NONE →
    certcheck_mach.OPQ_IN_REG.val ≤ c.val →
    c.val < certcheck_mach.OPQ_IN_REG.val + certcheck_mach.IN_REG_LIMIT.val →
    ∃ r ∈ roles.val, r.val = c.val - certcheck_mach.OPQ_IN_REG.val

theorem leaves_body {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {roles : Slice Std.U32} {f : Bool}
    {i : Std.Usize} {y' : Bool × Std.Usize}
    (h : certcheck_mach.reg_leaves_ok_loop0.body ar roles f i = ok (cont y')) :
    y'.2.val = i.val + 1 ∧ ∃ n, ar.nodes.val[i.val]? = some n ∧
      (y'.1 = true → f = true ∧ LeafOk roles n) := by
  unfold certcheck_mach.reg_leaves_ok_loop0.body at h
  by_cases hc : i < alloc.vec.Vec.len ar.nodes
  · rw [if_pos hc] at h
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, hn⟩ := vidx_ok _ _ _ hn
    have hget : ar.nodes.val[i.val]? = some n := by
      rw [hn]; exact List.getElem?_eq_getElem hlt
    cases n with
    | Opaque c a b =>
      dsimp only at h
      by_cases h1 : c >= certcheck_mach.OPQ_IN_REG
      · rw [if_pos h1] at h
        obtain ⟨l, hl, h⟩ := (bind_eq_ok _ _ _).mp h
        have hlv := add32 hl
        by_cases h2 : c < l
        · rw [if_pos h2] at h
          by_cases h3 : a = ssa_sym.sym.NONE
          · rw [if_pos h3] at h
            by_cases h4 : b = ssa_sym.sym.NONE
            · rw [if_pos h4] at h
              obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨fd, hfd, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [ControlFlow.cont.injEq] at e
              subst e
              refine ⟨add1 hi3, _, hget, fun ht => ?_⟩
              by_cases hfdt : fd = true
              · rw [if_pos hfdt] at hf2
                cases Result.ok_injective hf2
                refine ⟨ht, fun c' hc' _ _ => ?_⟩
                cases hc'
                exact ⟨r, find_loop hfd hfdt, sub32 hr⟩
              · rw [if_neg hfdt] at hf2
                cases Result.ok_injective hf2
                cases ht
            · rw [if_neg h4] at h
              obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [ControlFlow.cont.injEq] at e
              subst e
              refine ⟨add1 hi3, _, hget, fun ht => ⟨ht, fun c' hc' _ _ => ?_⟩⟩
              cases hc'
              exact absurd rfl h4
          · rw [if_neg h3] at h
            obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h
            simp only [ControlFlow.cont.injEq] at e
            subst e
            refine ⟨add1 hi3, _, hget, fun ht => ⟨ht, fun c' hc' _ _ => ?_⟩⟩
            cases hc'
            exact absurd rfl h3
        · rw [if_neg h2] at h
          obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq] at e
          subst e
          refine ⟨add1 hi3, _, hget, fun ht => ⟨ht, fun c' hc' _ hlt' => ?_⟩⟩
          cases hc'
          exfalso; apply h2; scalar_tac
      · rw [if_neg h1] at h
        obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨add1 hi3, _, hget, fun ht => ⟨ht, fun c' hc' hge _ => ?_⟩⟩
        cases hc'
        exfalso; apply h1; scalar_tac
    | _ =>
      dsimp only at h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact ⟨add1 hi2, _, hget, fun ht => ⟨ht, fun c hc => by cases hc⟩⟩
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem leaves_done {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {roles : Slice Std.U32} {f : Bool}
    {i : Std.Usize} {b : Bool}
    (h : certcheck_mach.reg_leaves_ok_loop0.body ar roles f i = ok (done b)) :
    b = f ∧ ar.nodes.val.length ≤ i.val := by
  unfold certcheck_mach.reg_leaves_ok_loop0.body at h
  by_cases hc : i < alloc.vec.Vec.len ar.nodes
  · rw [if_pos hc] at h
    obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exfalso
    cases n with
    | Opaque c a b =>
      dsimp only at h
      by_cases h1 : c >= certcheck_mach.OPQ_IN_REG
      · rw [if_pos h1] at h
        obtain ⟨l, -, h⟩ := (bind_eq_ok _ _ _).mp h
        by_cases h2 : c < l
        · rw [if_pos h2] at h
          by_cases h3 : a = ssa_sym.sym.NONE
          · rw [if_pos h3] at h
            by_cases h4 : b = ssa_sym.sym.NONE
            · rw [if_pos h4] at h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              cases Result.ok_injective h
            · rw [if_neg h4] at h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              cases Result.ok_injective h
          · rw [if_neg h3] at h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            cases Result.ok_injective h
        · rw [if_neg h2] at h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          cases Result.ok_injective h
      · rw [if_neg h1] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
    | _ =>
      dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, ?_⟩
    have : ¬ i.val < (alloc.vec.Vec.len ar.nodes).val := hc
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
    omega

/-- **`reg_leaves_ok` passes only when every register read leaf of the arena is a register role.** -/
theorem reg_leaves_ok_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {roles : Slice Std.U32}
    (h : certcheck_mach.reg_leaves_ok ar roles = ok true) :
    ∀ (k : Nat) (n : Node), ar.nodes.val[k]? = some n → LeafOk roles n := by
  unfold certcheck_mach.reg_leaves_ok certcheck_mach.reg_leaves_ok_loop0 at h
  refine (loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.reg_leaves_ok_loop0.body ar roles y.1 y.2)
    (fun y => y.1 = true → ∀ (k : Nat) (n : Node), k < y.2.val → ar.nodes.val[k]? = some n →
      LeafOk roles n)
    (fun b => b = true → ∀ (k : Nat) (n : Node), ar.nodes.val[k]? = some n → LeafOk roles n)
    ?_ ?_ (true, 0#usize) true ?_ h) rfl
  · intro y y' hy hb ht k n hk hkn
    obtain ⟨h2, m, hm, hf⟩ := leaves_body hb
    obtain ⟨hfy, hlm⟩ := hf ht
    rw [h2] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact hy hfy k n hlt hkn
    · subst heq
      rw [hm] at hkn
      cases hkn
      exact hlm
  · intro y b hy hb ht k n hkn
    obtain ⟨hbf, hlen⟩ := leaves_done hb
    subst hbf
    have hk : k < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hkn).1
    exact hy ht k n (by omega) hkn
  · intro _ k n hk
    simp at hk

/-! ## `seg_writes_ok` -/

theorem sget {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  obtain ⟨hi, he⟩ := sidx h
  rw [he]
  exact List.getElem?_eq_getElem hi

theorem vget {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, he⟩ := vidx_ok _ _ _ h
  rw [he]
  exact List.getElem?_eq_getElem hi

/-- A write to a register writes a register of `roles`. -/
def WriteOk (roles : Slice Std.U32) (w : opt_verify.seg.Write) : Prop :=
  ∀ r, w.loc = .Reg r → r ∈ roles.val

theorem writes_body {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s j k : Std.Usize} {f : Bool} {y' : Bool × Std.Usize}
    (h : certcheck_mach.seg_writes_ok_loop0_loop0_loop0.body segs roles s j f k = ok (cont y')) :
    y'.2.val = k.val + 1 ∧ ∃ seg st w, segs.val[s.val]? = some seg ∧
      seg.steps.val[j.val]? = some st ∧ st.writes.val[k.val]? = some w ∧
      (y'.1 = true → f = true ∧ WriteOk roles w) := by
  unfold certcheck_mach.seg_writes_ok_loop0_loop0_loop0.body at h
  obtain ⟨seg, hseg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  have g1 := sget hseg
  have g2 := vget hst
  by_cases hc : k < alloc.vec.Vec.len st.writes
  · rw [if_pos hc] at h
    obtain ⟨st1, hst1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 : st1 = st := by
      have g := vget hst1
      rw [g2] at g
      exact (Option.some.inj g).symm
    subst e1
    have g3 := vget hw
    cases hl : w.loc with
    | Reg r =>
      rw [hl] at h
      dsimp only at h
      obtain ⟨fd, hfd, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine ⟨add1 hk1, _, _, _, g1, g2, g3, fun ht => ?_⟩
      rw [find_seg_eq] at hfd
      by_cases hfdt : fd = true
      · rw [if_pos hfdt] at hf2
        cases Result.ok_injective hf2
        refine ⟨ht, fun r' hr' => ?_⟩
        rw [hl] at hr'
        cases hr'
        exact find_loop hfd hfdt
      · rw [if_neg hfdt] at hf2
        cases Result.ok_injective hf2
        cases ht
    | Mem a b =>
      rw [hl] at h
      dsimp only at h
      obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine ⟨add1 hk1, _, _, _, g1, g2, g3, fun ht => ⟨ht, fun r' hr' => ?_⟩⟩
      rw [hl] at hr'
      cases hr'
    | Flags =>
      rw [hl] at h
      dsimp only at h
      obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine ⟨add1 hk1, _, _, _, g1, g2, g3, fun ht => ⟨ht, fun r' hr' => ?_⟩⟩
      rw [hl] at hr'
      cases hr'
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem writes_done {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s j k : Std.Usize} {f b : Bool}
    (h : certcheck_mach.seg_writes_ok_loop0_loop0_loop0.body segs roles s j f k = ok (done b)) :
    b = f ∧ ∃ seg st, segs.val[s.val]? = some seg ∧ seg.steps.val[j.val]? = some st ∧
      st.writes.val.length ≤ k.val := by
  unfold certcheck_mach.seg_writes_ok_loop0_loop0_loop0.body at h
  obtain ⟨seg, hseg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : k < alloc.vec.Vec.len st.writes
  · rw [if_pos hc] at h
    obtain ⟨st1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exfalso
    cases hl : w.loc with
    | Reg r =>
      rw [hl] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Mem a b =>
      rw [hl] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Flags =>
      rw [hl] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, seg, st, sget hseg, vget hst, ?_⟩
    have : ¬ k.val < (alloc.vec.Vec.len st.writes).val := hc
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
    omega

/-- One step's writes: all register writes are register roles. -/
def StepOk (roles : Slice Std.U32) (st : opt_verify.seg.SymStep) : Prop :=
  ∀ (k : Nat) (w : opt_verify.seg.Write), st.writes.val[k]? = some w → WriteOk roles w

/-- The write loop of step `j` of segment `s`, from 0. -/
theorem writes_loop {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s j : Std.Usize} {f b : Bool}
    (h : certcheck_mach.seg_writes_ok_loop0_loop0_loop0 segs roles f s j 0#usize = ok b) :
    b = true → f = true ∧ ∀ seg st, segs.val[s.val]? = some seg →
      seg.steps.val[j.val]? = some st → StepOk roles st := by
  unfold certcheck_mach.seg_writes_ok_loop0_loop0_loop0 at h
  refine loop_success
    (fun (y : Bool × Std.Usize) =>
      certcheck_mach.seg_writes_ok_loop0_loop0_loop0.body segs roles s j y.1 y.2)
    (fun y => y.1 = true → f = true ∧ ∀ seg st, segs.val[s.val]? = some seg →
      seg.steps.val[j.val]? = some st → ∀ (k : Nat) (w : opt_verify.seg.Write), k < y.2.val →
      st.writes.val[k]? = some w → WriteOk roles w)
    (fun b => b = true → f = true ∧ ∀ seg st, segs.val[s.val]? = some seg →
      seg.steps.val[j.val]? = some st → StepOk roles st)
    ?_ ?_ (f, 0#usize) b ?_ h
  · intro y y' hy hb ht
    obtain ⟨h2, seg, st, w, hseg, hst, hw, hf⟩ := writes_body hb
    obtain ⟨hfy, hwo⟩ := hf ht
    obtain ⟨hf0, hall⟩ := hy hfy
    refine ⟨hf0, fun seg' st' hseg' hst' k w' hk hkw => ?_⟩
    rw [h2] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact hall seg' st' hseg' hst' k w' hlt hkw
    · subst heq
      rw [hseg] at hseg'; cases hseg'
      rw [hst] at hst'; cases hst'
      rw [hw] at hkw; cases hkw
      exact hwo
  · intro y b hy hb ht
    obtain ⟨hbf, seg, st, hseg, hst, hlen⟩ := writes_done hb
    subst hbf
    obtain ⟨hf0, hall⟩ := hy ht
    refine ⟨hf0, fun seg' st' hseg' hst' => ?_⟩
    rw [hseg] at hseg'; cases hseg'
    rw [hst] at hst'; cases hst'
    unfold StepOk
    intro k w hkw
    have hk : k < st.writes.val.length := (List.getElem?_eq_some_iff.mp hkw).1
    exact hall seg st hseg hst k w (by omega) hkw
  · intro hf
    exact ⟨hf, fun _ _ _ _ k _ hk => by simp at hk⟩

/-- One segment's steps: every step's register writes are register roles. -/
def SegOk (roles : Slice Std.U32) (seg : opt_verify.seg.Segment) : Prop :=
  ∀ (j : Nat) (st : opt_verify.seg.SymStep), seg.steps.val[j]? = some st → StepOk roles st

theorem steps_body {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s j : Std.Usize} {f : Bool} {y' : Bool × Std.Usize}
    (h : certcheck_mach.seg_writes_ok_loop0_loop0.body segs roles s f j = ok (cont y')) :
    y'.2.val = j.val + 1 ∧ (y'.1 = true → f = true ∧ ∀ seg st, segs.val[s.val]? = some seg →
      seg.steps.val[j.val]? = some st → StepOk roles st) := by
  unfold certcheck_mach.seg_writes_ok_loop0_loop0.body at h
  obtain ⟨seg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : j < alloc.vec.Vec.len seg.steps
  · rw [if_pos hc] at h
    obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    exact ⟨add1 hj1, writes_loop hf2⟩
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem steps_done {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s j : Std.Usize} {f b : Bool}
    (h : certcheck_mach.seg_writes_ok_loop0_loop0.body segs roles s f j = ok (done b)) :
    b = f ∧ ∃ seg, segs.val[s.val]? = some seg ∧ seg.steps.val.length ≤ j.val := by
  unfold certcheck_mach.seg_writes_ok_loop0_loop0.body at h
  obtain ⟨seg, hseg, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : j < alloc.vec.Vec.len seg.steps
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, seg, sget hseg, ?_⟩
    have : ¬ j.val < (alloc.vec.Vec.len seg.steps).val := hc
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
    omega

theorem steps_loop {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s : Std.Usize} {f b : Bool}
    (h : certcheck_mach.seg_writes_ok_loop0_loop0 segs roles f s 0#usize = ok b) :
    b = true → f = true ∧ ∀ seg, segs.val[s.val]? = some seg → SegOk roles seg := by
  unfold certcheck_mach.seg_writes_ok_loop0_loop0 at h
  refine loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.seg_writes_ok_loop0_loop0.body segs roles s y.1 y.2)
    (fun y => y.1 = true → f = true ∧ ∀ seg, segs.val[s.val]? = some seg →
      ∀ (j : Nat) (st : opt_verify.seg.SymStep), j < y.2.val → seg.steps.val[j]? = some st →
      StepOk roles st)
    (fun b => b = true → f = true ∧ ∀ seg, segs.val[s.val]? = some seg → SegOk roles seg)
    ?_ ?_ (f, 0#usize) b ?_ h
  · intro y y' hy hb ht
    obtain ⟨h2, hf⟩ := steps_body hb
    obtain ⟨hfy, hst⟩ := hf ht
    obtain ⟨hf0, hall⟩ := hy hfy
    refine ⟨hf0, fun seg hseg j st hj hjs => ?_⟩
    rw [h2] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hall seg hseg j st hlt hjs
    · subst heq
      exact hst seg st hseg hjs
  · intro y b hy hb ht
    obtain ⟨hbf, seg, hseg, hlen⟩ := steps_done hb
    subst hbf
    obtain ⟨hf0, hall⟩ := hy ht
    refine ⟨hf0, fun seg' hseg' => ?_⟩
    rw [hseg] at hseg'; cases hseg'
    unfold SegOk
    intro j st hjs
    have hj : j < seg.steps.val.length := (List.getElem?_eq_some_iff.mp hjs).1
    exact hall seg hseg j st (by omega) hjs
  · intro hf
    exact ⟨hf, fun _ _ j _ hj => by simp at hj⟩

theorem segs_body {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s : Std.Usize} {f : Bool} {y' : Bool × Std.Usize}
    (h : certcheck_mach.seg_writes_ok_loop0.body segs roles f s = ok (cont y')) :
    y'.2.val = s.val + 1 ∧ (y'.1 = true → f = true ∧
      ∀ seg, segs.val[s.val]? = some seg → SegOk roles seg) := by
  unfold certcheck_mach.seg_writes_ok_loop0.body at h
  by_cases hc : s < Slice.len segs
  · rw [if_pos hc] at h
    obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    exact ⟨add1 hs1, steps_loop hf2⟩
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem segs_done {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    {s : Std.Usize} {f b : Bool}
    (h : certcheck_mach.seg_writes_ok_loop0.body segs roles f s = ok (done b)) :
    b = f ∧ segs.val.length ≤ s.val := by
  unfold certcheck_mach.seg_writes_ok_loop0.body at h
  by_cases hc : s < Slice.len segs
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, ?_⟩
    have : ¬ s.val < (Slice.len segs).val := hc
    simp only [Slice.len_val, Slice.length] at this
    omega

/-- **`seg_writes_ok` passes only when every register a segment step writes is a register role.** -/
theorem seg_writes_ok_sound {segs : Slice opt_verify.seg.Segment} {roles : Slice Std.U32}
    (h : certcheck_mach.seg_writes_ok segs roles = ok true) :
    ∀ (s : Nat) (seg : opt_verify.seg.Segment), segs.val[s]? = some seg → SegOk roles seg := by
  unfold certcheck_mach.seg_writes_ok certcheck_mach.seg_writes_ok_loop0 at h
  refine (loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.seg_writes_ok_loop0.body segs roles y.1 y.2)
    (fun y => y.1 = true → ∀ (s : Nat) (seg : opt_verify.seg.Segment), s < y.2.val →
      segs.val[s]? = some seg → SegOk roles seg)
    (fun b => b = true → ∀ (s : Nat) (seg : opt_verify.seg.Segment), segs.val[s]? = some seg →
      SegOk roles seg)
    ?_ ?_ (true, 0#usize) true ?_ h) rfl
  · intro y y' hy hb ht s seg hs hss
    obtain ⟨h2, hf⟩ := segs_body hb
    obtain ⟨hfy, hseg⟩ := hf ht
    rw [h2] at hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · exact hy hfy s seg hlt hss
    · subst heq
      exact hseg seg hss
  · intro y b hy hb ht s seg hss
    obtain ⟨hbf, hlen⟩ := segs_done hb
    subst hbf
    have hs : s < segs.val.length := (List.getElem?_eq_some_iff.mp hss).1
    exact hy ht s seg (by omega) hss
  · intro _ s seg hs
    simp at hs

/-! ## `contract_regs_ok` -/

theorem find_contract_eq :
    certcheck_mach.contract_regs_ok_loop0_loop0_loop0 = certcheck_mach.reg_leaves_ok_loop0_loop0 := by
  funext roles r f k
  unfold certcheck_mach.contract_regs_ok_loop0_loop0_loop0 certcheck_mach.reg_leaves_ok_loop0_loop0
    certcheck_mach.contract_regs_ok_loop0_loop0_loop0.body
    certcheck_mach.reg_leaves_ok_loop0_loop0.body
  rfl

/-- A contract location that is a register names a register of `roles`. -/
def LocOk (roles : Slice Std.U32) (p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) : Prop :=
  ∀ r, p.1 = .Reg r → r ∈ roles.val

/-- Every register a contract names (`mach_locs`) is of `roles`. -/
def ContractOk (roles : Slice Std.U32) (ce : BeamcCore.Opt.certfmt.ContractExt) : Prop :=
  ∀ (i : Nat) (p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning), ce.mach_locs.val[i]? = some p →
    LocOk roles p

theorem locs_body {v : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt} {roles : Slice Std.U32}
    {c i : Std.Usize} {f : Bool} {y' : Bool × Std.Usize}
    (h : certcheck_mach.contract_regs_ok_loop0_loop0.body v roles c f i = ok (cont y')) :
    y'.2.val = i.val + 1 ∧ ∃ ce p, v.val[c.val]? = some ce ∧ ce.mach_locs.val[i.val]? = some p ∧
      (y'.1 = true → f = true ∧ LocOk roles p) := by
  unfold certcheck_mach.contract_regs_ok_loop0_loop0.body at h
  obtain ⟨ce, hce, h⟩ := (bind_eq_ok _ _ _).mp h
  have g1 := vget hce
  by_cases hc : i < alloc.vec.Vec.len ce.mach_locs
  · rw [if_pos hc] at h
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    have g2 := vget hp
    obtain ⟨ml, mm⟩ := p
    cases ml with
    | Reg r =>
      obtain ⟨fd, hfd, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine ⟨add1 hi2, _, _, g1, g2, fun ht => ?_⟩
      rw [find_contract_eq] at hfd
      by_cases hfdt : fd = true
      · rw [if_pos hfdt] at hf2
        cases Result.ok_injective hf2
        refine ⟨ht, fun r' hr' => ?_⟩
        cases hr'
        exact find_loop hfd hfdt
      · rw [if_neg hfdt] at hf2
        cases Result.ok_injective hf2
        cases ht
    | Slot a =>
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact ⟨add1 hi2, _, _, g1, g2, fun ht => ⟨ht, fun r' hr' => by cases hr'⟩⟩
    | CtxWord a =>
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact ⟨add1 hi2, _, _, g1, g2, fun ht => ⟨ht, fun r' hr' => by cases hr'⟩⟩
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem locs_done {v : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt} {roles : Slice Std.U32}
    {c i : Std.Usize} {f b : Bool}
    (h : certcheck_mach.contract_regs_ok_loop0_loop0.body v roles c f i = ok (done b)) :
    b = f ∧ ∃ ce, v.val[c.val]? = some ce ∧ ce.mach_locs.val.length ≤ i.val := by
  unfold certcheck_mach.contract_regs_ok_loop0_loop0.body at h
  obtain ⟨ce, hce, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : i < alloc.vec.Vec.len ce.mach_locs
  · rw [if_pos hc] at h
    obtain ⟨p, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exfalso
    obtain ⟨ml, mm⟩ := p
    cases ml with
    | Reg r =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Slot a =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | CtxWord a =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, ce, vget hce, ?_⟩
    have : ¬ i.val < (alloc.vec.Vec.len ce.mach_locs).val := hc
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
    omega

theorem locs_loop {v : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt} {roles : Slice Std.U32}
    {c : Std.Usize} {f b : Bool}
    (h : certcheck_mach.contract_regs_ok_loop0_loop0 v roles f c 0#usize = ok b) :
    b = true → f = true ∧ ∀ ce, v.val[c.val]? = some ce → ContractOk roles ce := by
  unfold certcheck_mach.contract_regs_ok_loop0_loop0 at h
  refine loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.contract_regs_ok_loop0_loop0.body v roles c y.1 y.2)
    (fun y => y.1 = true → f = true ∧ ∀ ce, v.val[c.val]? = some ce →
      ∀ (i : Nat) (p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning), i < y.2.val →
      ce.mach_locs.val[i]? = some p → LocOk roles p)
    (fun b => b = true → f = true ∧ ∀ ce, v.val[c.val]? = some ce → ContractOk roles ce)
    ?_ ?_ (f, 0#usize) b ?_ h
  · intro y y' hy hb ht
    obtain ⟨h2, ce, p, hce, hp, hf⟩ := locs_body hb
    obtain ⟨hfy, hpo⟩ := hf ht
    obtain ⟨hf0, hall⟩ := hy hfy
    refine ⟨hf0, fun ce' hce' i p' hi hip => ?_⟩
    rw [h2] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact hall ce' hce' i p' hlt hip
    · subst heq
      rw [hce] at hce'; cases hce'
      rw [hp] at hip; cases hip
      exact hpo
  · intro y b hy hb ht
    obtain ⟨hbf, ce, hce, hlen⟩ := locs_done hb
    subst hbf
    obtain ⟨hf0, hall⟩ := hy ht
    refine ⟨hf0, fun ce' hce' => ?_⟩
    rw [hce] at hce'; cases hce'
    unfold ContractOk
    intro i p hip
    have hi : i < ce.mach_locs.val.length := (List.getElem?_eq_some_iff.mp hip).1
    exact hall ce hce i p (by omega) hip
  · intro hf
    exact ⟨hf, fun _ _ _ _ hi => by simp at hi⟩

theorem contracts_body {cert : BeamcCore.Opt.certfmt.Cert} {roles : Slice Std.U32}
    {c : Std.Usize} {f : Bool} {y' : Bool × Std.Usize}
    (h : certcheck_mach.contract_regs_ok_loop0.body cert roles f c = ok (cont y')) :
    y'.2.val = c.val + 1 ∧ (y'.1 = true → f = true ∧
      ∀ ce, cert.contracts.val[c.val]? = some ce → ContractOk roles ce) := by
  unfold certcheck_mach.contract_regs_ok_loop0.body at h
  by_cases hc : c < alloc.vec.Vec.len cert.contracts
  · rw [if_pos hc] at h
    obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    exact ⟨add1 hc1, locs_loop hf2⟩
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem contracts_done {cert : BeamcCore.Opt.certfmt.Cert} {roles : Slice Std.U32}
    {c : Std.Usize} {f b : Bool}
    (h : certcheck_mach.contract_regs_ok_loop0.body cert roles f c = ok (done b)) :
    b = f ∧ cert.contracts.val.length ≤ c.val := by
  unfold certcheck_mach.contract_regs_ok_loop0.body at h
  by_cases hc : c < alloc.vec.Vec.len cert.contracts
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, ?_⟩
    have : ¬ c.val < (alloc.vec.Vec.len cert.contracts).val := hc
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
    omega

/-- **`contract_regs_ok` passes only when every register a cut contract names is a register
role** (the walk's register file at a cut starts with role registers only; reviewer B, #2039). -/
theorem contract_regs_ok_sound {cert : BeamcCore.Opt.certfmt.Cert} {roles : Slice Std.U32}
    (h : certcheck_mach.contract_regs_ok cert roles = ok true) :
    ∀ (c : Nat) (ce : BeamcCore.Opt.certfmt.ContractExt), cert.contracts.val[c]? = some ce →
      ContractOk roles ce := by
  unfold certcheck_mach.contract_regs_ok certcheck_mach.contract_regs_ok_loop0 at h
  refine (loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.contract_regs_ok_loop0.body cert roles y.1 y.2)
    (fun y => y.1 = true → ∀ (c : Nat) (ce : BeamcCore.Opt.certfmt.ContractExt), c < y.2.val →
      cert.contracts.val[c]? = some ce → ContractOk roles ce)
    (fun b => b = true → ∀ (c : Nat) (ce : BeamcCore.Opt.certfmt.ContractExt),
      cert.contracts.val[c]? = some ce → ContractOk roles ce)
    ?_ ?_ (true, 0#usize) true ?_ h) rfl
  · intro y y' hy hb ht c ce hc hcc
    obtain ⟨h2, hf⟩ := contracts_body hb
    obtain ⟨hfy, hce⟩ := hf ht
    rw [h2] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
    · exact hy hfy c ce hlt hcc
    · subst heq
      exact hce ce hcc
  · intro y b hy hb ht c ce hcc
    obtain ⟨hbf, hlen⟩ := contracts_done hb
    subst hbf
    have hc : c < cert.contracts.val.length := (List.getElem?_eq_some_iff.mp hcc).1
    exact hy ht c ce (by omega) hcc
  · intro _ c ce hc
    simp at hc

/-! ## `check_mach` acceptance -/

theorem rej {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : (ok (opt_verify.REJECT_SIZE, a) : Result (Std.U8 × BeamcCore.Opt.ssa_sym.sym.Arena)) =
      ok (opt_verify.VALID, a')) : False :=
  absurd (Prod.mk.inj (Result.ok_injective h)).1
    (by unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)

/-- **An accepted `check_mach` passed all three register-role checks**, on its final arena `ar'`
and the ABI's `reg_roles` (with `arena_facts_ok` and an accepted `check_mach_listed`). -/
theorem checkMach_roles {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar')) :
    certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi = ok (opt_verify.VALID, ar') ∧
    certcheck_mach.arena_facts_ok ar' = ok true ∧
    certcheck_mach.reg_leaves_ok ar' (alloc.vec.Vec.deref abi.reg_roles) = ok true ∧
    certcheck_mach.seg_writes_ok segs (alloc.vec.Vec.deref abi.reg_roles) = ok true ∧
    certcheck_mach.contract_regs_ok cert (alloc.vec.Vec.deref abi.reg_roles) = ok true ∧
    certcheck_mach.typed_ops_ok ar' f = ok true := by
  unfold certcheck_mach.path_check.check_mach at h
  obtain ⟨⟨code, ar1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (code != opt_verify.VALID) = true then _ else _) = _ at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h
    obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    subst e1
    simp at hc
  rw [if_neg hc] at h
  have hcv : code = opt_verify.VALID := by
    first
    | (by_contra hne; exact hc (by simp [hne]))
    | exact UScalar.eq_of_val_eq (by simpa using hc)
  subst hcv
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · exact (rej (by simpa using h)).elim
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1
  · exact (rej (by simpa using h)).elim
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b2
  · exact (rej (by simpa using h)).elim
  simp only [↓reduceIte] at h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b3
  · exact (rej (by simpa using h)).elim
  simp only [↓reduceIte] at h
  obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b4
  · exact (rej (by simpa using h)).elim
  simp only [↓reduceIte] at h
  obtain ⟨c1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨-, e2⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e2
  exact ⟨hl, hb, hb1, hb2, hb3, hb4⟩

/-- **BAR-NC-KEEP, checker side**: an accepted `check_mach` gives the three register-role facts —
every register read leaf of its final arena, every register a segment step writes and every
register a cut contract names is of `abi.reg_roles`. -/
theorem checkMach_roles_sound {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar')) :
    (∀ (k : Nat) (n : Node), ar'.nodes.val[k]? = some n →
      LeafOk (alloc.vec.Vec.deref abi.reg_roles) n) ∧
    (∀ (s : Nat) (seg : opt_verify.seg.Segment), segs.val[s]? = some seg →
      SegOk (alloc.vec.Vec.deref abi.reg_roles) seg) ∧
    (∀ (c : Nat) (ce : BeamcCore.Opt.certfmt.ContractExt), cert.contracts.val[c]? = some ce →
      ContractOk (alloc.vec.Vec.deref abi.reg_roles) ce) := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := checkMach_roles h
  exact ⟨reg_leaves_ok_sound h1, seg_writes_ok_sound h2, contract_regs_ok_sound h3⟩

/-! ## Bridges to BAR-NC-KEEP part C (`RegsIn`) and the assembly of `keepW` -/

/-- **A register the checker decodes from an allowed leaf is a role** (`LeafOk` in the form
`RegsIn.LeavesIn` reads: `certcheck_mach.leaf n = ok (some (.Reg r))`). -/
theorem leaf_reg_role {roles : Slice Std.U32} {n : Node} {r : Std.U32} (hok : LeafOk roles n)
    (h : certcheck_mach.leaf n = ok (some (.Reg r))) : r ∈ roles.val := by
  have hd := BeamcProofs.CertCheck.LeafDecode.leaf_decode h
  obtain ⟨c1, c2, c3, c4, c5⟩ := BeamcProofs.CertCheck.LeafDecode.consts
  cases n with
  | Opaque k a b =>
    simp only [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, Option.map,
      BeamcProofs.CertCheck.LeafDecode.leafW] at hd
    split_ifs at hd with h1 h2 h3
    · simp at hd
    · obtain ⟨g1, g2, ga, gb⟩ := h2
      have key : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 → BitVec.ofNat 32 a = BitVec.ofNat 32 b →
          a = b := by
        intro a b ha hb e
        have := congrArg BitVec.toNat e
        have ha' : a < 4294967296 := ha
        have hb' : b < 4294967296 := hb
        simp only [BitVec.toNat_ofNat] at this
        first | omega | (simp at this; omega)
      have hb : BitVec.ofNat 32 (k.val - 509607936) = BitVec.ofNat 32 r.val := by
        simp only [Option.some.injEq, BeamcProofs.SsaSym.W.WNode.InReg.injEq] at hd
        first | exact congrArg UScalar.bv hd | exact hd | (cases hd; rfl)
      have hkr : r.val = k.val - 509607936 :=
        (key _ _ (by omega) r.bv.isLt hb).symm
      have ea : a = ssa_sym.sym.NONE := by
        apply UScalar.eq_of_val_eq; rw [c5]; exact ga
      have eb : b = ssa_sym.sym.NONE := by
        apply UScalar.eq_of_val_eq; rw [c5]; exact gb
      subst ea eb
      obtain ⟨q, hq, hqv⟩ := hok k rfl (by rw [c2]; exact g1) (by rw [c2, c4]; simp; omega)
      have : q = r := UScalar.eq_of_val_eq (by rw [hqv, hkr, c2]; rfl)
      subst this
      exact hq
    · simp at hd
  | _ => simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf] at hd

/-- **The final arena's leaves, from an accepted `check_mach`**, in `RegsIn.LeavesIn`'s form. -/
theorem checkMach_leaves {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar')) :
    ∀ (i : Nat) (n : Node) (r : Std.U32), ar'.nodes.val[i]? = some n →
      certcheck_mach.leaf n = ok (some (.Reg r)) → r ∈ (alloc.vec.Vec.deref abi.reg_roles).val :=
  fun i n _ hn hl => leaf_reg_role ((checkMach_roles_sound h).1 i n hn) hl

/-- **Every write of a segment of an accepted `check_mach`**, in `RegsIn.SegWritesIn`'s form. -/
theorem checkMach_segWrites {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar'))
    {i : Nat} {s : opt_verify.seg.Segment} (hs : segs.val[i]? = some s) :
    ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      ∀ k (hk : k < stp.writes.val.length) rr, stp.writes.val[k].loc = .Reg rr →
      rr ∈ (alloc.vec.Vec.deref abi.reg_roles).val :=
  fun j stp hj k hk rr hl =>
    (checkMach_roles_sound h).2.1 i s hs j stp hj k _ (List.getElem?_eq_getElem hk) rr hl

/-- **`keepW`, assembled** (BAR-NC-KEEP): a register that holds a node (`Holds`) is a role, `sp`
or `ctx` (part C, `RegsIn`); a role the barrier step does not write is one the call keeps (part A,
`call_clobbers`' `Covers`: `Keep`); and the call keeps the words of `Keep`, `sp` and `ctx` (part B,
`RowSat`'s register frame). So the call keeps every register holding a node that the step does not
write. -/
theorem keepW_of {Holds : Nat → Nat → Prop} {Role Keep : Nat → Prop} {sp ctx : Nat}
    {writes : List opt_verify.seg.Write} {regA regB : Nat → BitVec 64}
    (partC : ∀ r y, Holds r y → Role r ∨ r = sp ∨ r = ctx)
    (partA : ∀ r, Role r → ¬ Keep r → ∃ (j : Nat) (hj : j < writes.length) (r' : Std.U32),
      writes[j].loc = .Reg r' ∧ r'.val = r)
    (partB : ∀ r, Keep r ∨ r = sp ∨ r = ctx → regB r = regA r) :
    ∀ r y, Holds r y →
      (∀ j (hj : j < writes.length) (r' : Std.U32), writes[j].loc = .Reg r' → r'.val ≠ r) →
      regB r = regA r := by
  intro r y hh hnw
  rcases partC r y hh with hr | hr | hr
  · by_cases hk : Keep r
    · exact partB r (.inl hk)
    · obtain ⟨j, hj, r', hl, he⟩ := partA r hr hk
      exact absurd he (hnw j hj r' hl)
  · exact partB r (.inr (.inl hr))
  · exact partB r (.inr (.inr hr))

end BeamcProofs.CertCheck.RegRoles
