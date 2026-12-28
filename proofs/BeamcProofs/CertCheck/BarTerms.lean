import BeamcProofs.SsaSym.Extracted
import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.ResVal
import BeamcProofs.CertCheck.StartTerms
import BeamcProofs.CertCheck.PendFreeStart

/-! # The term facts a barrier adds are terms' leaves (LV, BAR-TGT: `ViewFacts`' terms)

`finish_barrier` appends `term_subset`'s nodes to `st.terms`: a result that is no value node (a new `Fresh`),
or a paired value node in `term_res`, the `Term`-typed ones among the path's paired results (`term_results`,
computed once at the start and never changed by the target walk). So `barTerms_at`: each is a result, and a
`Fresh` node or the leaf of a `Term`-typed value. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarTerms

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EventBarrier (BarParts)

/-- Node `t` of `ar` is the leaf of a `Term`-typed value. -/
def TermLeaf (f : BeamcCore.Opt.ssa.SsaFunction) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (t : Std.U32) : Prop :=
  ∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧ f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term

theorem TermLeaf.mono {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) {t : Std.U32} (h : TermLeaf f ar t) : TermLeaf f ar' t := by
  obtain ⟨u, hu, ty⟩ := h
  exact ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hu, ty⟩

/-- `contains_u32` answering `true`: `x` is in `xs`. -/
theorem contains_u32_true {xs : Slice Std.U32} {x : Std.U32}
    (h : certcheck_mach.path_check.contains_u32 xs x = ok true) : x ∈ xs.val := by
  unfold certcheck_mach.path_check.contains_u32 certcheck_mach.path_check.contains_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (p : Bool × Std.Usize) => certcheck_mach.path_check.contains_u32_loop.body xs x p.1 p.2)
    (fun p => p.1 = true → x ∈ xs.val) (fun b => b = true → x ∈ xs.val) ?_ ?_ (false, 0#usize) true
    (by intro h; cases h) h rfl
  · rintro ⟨found, i⟩ ⟨found', i'⟩ inv step
    unfold certcheck_mach.path_check.contains_u32_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · split at step
      · simp at step
      · obtain ⟨v, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hlt, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hv
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        intro hd
        rw [← of_decide_eq_true hd]
        exact List.getElem_mem hlt
    · simp at step
  · rintro ⟨found, i⟩ b inv step
    unfold certcheck_mach.path_check.contains_u32_loop.body at step
    dsimp only at step inv
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
        subst step; exact inv
      · obtain ⟨v, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
      subst step; exact inv

/-- **`term_subset_paired`**: every term fact is one of the path's `Term`-typed paired results. -/
theorem termSubsetPaired_shape {res term_res : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.term_subset_paired res term_res = ok out) :
    ∀ t ∈ out.val, t ∈ term_res.val := by
  unfold certcheck_mach.path_check.term_subset_paired certcheck_mach.path_check.term_subset_paired_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.term_subset_paired_loop.body res term_res y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, t ∈ term_res.val)
    (fun y => ∀ t ∈ y.val, t ∈ term_res.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_paired_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      subst step
      have ho : o1.val = o.val ∨ (o1.val = o.val ++ [x] ∧ x ∈ term_res.val) := by
        split at ho1
        · rename_i hbt
          subst hbt
          exact .inr ⟨BeamcProofs.Ssa.push_ok _ _ _ ho1, contains_u32_true hb⟩
        · have e := Result.ok_injective ho1; subst e; exact .inl rfl
      intro t ht
      rcases ho with ho | ⟨ho, hx⟩ <;> (try dsimp only at ht) <;> rw [ho] at ht
      · exact inv t ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact inv t ht
        · simp only [List.mem_singleton] at ht; subst ht; exact hx
    · simp at step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_paired_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step
      subst step; exact inv
  · intro t ht; simp at ht

/-- **`term_subset`**: a term fact is no value node, or one of the path's `Term`-typed paired results. -/
theorem termSubset_shape {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {res term_res : Slice Std.U32}
    {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.term_subset ar res term_res = ok out) :
    ∀ t ∈ out.val, (∀ u, ar.nodes.val[t.val]? ≠ some (.Val u)) ∨ t ∈ term_res.val := by
  unfold certcheck_mach.path_check.term_subset certcheck_mach.path_check.term_subset_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.term_subset_loop.body ar res term_res y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, (∀ u, ar.nodes.val[t.val]? ≠ some (.Val u)) ∨ t ∈ term_res.val)
    (fun y => ∀ t ∈ y.val, (∀ u, ar.nodes.val[t.val]? ≠ some (.Val u)) ∨ t ∈ term_res.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨n, hn, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨isv, hisv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      subst step
      have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      have ho : o1.val = o.val ∨ (o1.val = o.val ++ [x] ∧
          ((∀ u, ar.nodes.val[x.val]? ≠ some (.Val u)) ∨ x ∈ term_res.val)) := by
        split at ho1
        · obtain ⟨b, hb, ho1⟩ := (bind_eq_ok _ _ _).mp ho1
          split at ho1
          · rename_i hbt
            subst hbt
            exact .inr ⟨BeamcProofs.Ssa.push_ok _ _ _ ho1, .inr (contains_u32_true hb)⟩
          · have e := Result.ok_injective ho1; subst e; exact .inl rfl
        · rename_i hf
          refine .inr ⟨BeamcProofs.Ssa.push_ok _ _ _ ho1, .inl fun u hu => hf ?_⟩
          rw [hn] at hu
          obtain rfl := Option.some.inj hu
          exact (Result.ok_injective hisv).symm
      intro t ht
      rcases ho with ho | ⟨ho, hx⟩ <;> (try dsimp only at ht) <;> rw [ho] at ht
      · exact inv t ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact inv t ht
        · simp only [List.mem_singleton] at ht; subst ht; exact hx
    · simp at step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨isv, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step
      subst step; exact inv
  · intro t ht; simp at ht

/-! ## `term_results` -/

theorem term_lane_val_true {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {v : Std.U32} (h : certcheck_mach.path_check.term_lane_val ar f v = ok true) : TermLeaf f ar v := by
  unfold certcheck_mach.path_check.term_lane_val at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n with
  | Val u =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
      have hv : i2.val = u.val := by
        have e := Result.ok_injective hi2
        rw [← e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      refine ⟨u, hn, ?_⟩
      rw [← hv, List.getElem?_eq_getElem hlt]
      congr 1
      rw [BeamcProofs.SsaSym.Ext.vteq] at h
      have hd := of_decide_eq_true (Result.ok_injective h)
      revert hd
      cases f.val_types.val[i2.val] <;> simp [BeamcProofs.SsaSym.valTypeCode]
    · simp at h
  | _ => simp at h

theorem term_vals_of_typed {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {vs : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.term_vals_of ar f vs = ok out) : ∀ t ∈ out.val, TermLeaf f ar t := by
  unfold certcheck_mach.path_check.term_vals_of certcheck_mach.path_check.term_vals_of_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.term_vals_of_loop.body ar f vs y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, TermLeaf f ar t) (fun y => ∀ t ∈ y.val, TermLeaf f ar t) ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_vals_of_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      subst step
      intro t ht
      dsimp only at ht
      split at ho1
      · rename_i hbt
        subst hbt
        rw [BeamcProofs.Ssa.push_ok _ _ _ ho1] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact inv t ht
        · simp only [List.mem_singleton] at ht; subst ht; exact term_lane_val_true hb
      · have e := Result.ok_injective ho1; subst e; exact inv t ht
    · simp at step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_vals_of_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step
      subst step; exact inv
  · intro t ht; simp at ht

theorem concat_u32_mem {xs ys : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.concat_u32 xs ys = ok out) : ∀ t ∈ out.val, t ∈ xs.val ∨ t ∈ ys.val := by
  unfold certcheck_mach.path_check.concat_u32 at h
  obtain ⟨o0, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 : o0.val = xs.val := by
    have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 xs (fun _ _ => rfl)
    rw [h0] at spec
    exact (congrArg Slice.val ((Aeneas.Std.WP.spec_ok o0).mp spec)).symm
  unfold certcheck_mach.path_check.concat_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.concat_u32_loop.body ys y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, t ∈ xs.val ∨ t ∈ ys.val) (fun y => ∀ t ∈ y.val, t ∈ xs.val ∨ t ∈ ys.val)
    ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.concat_u32_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hl, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hx
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      subst step
      intro t ht
      dsimp only at ht
      rw [BeamcProofs.Ssa.push_ok _ _ _ ho1] at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact inv t ht
      · simp only [List.mem_singleton] at ht; subst ht; exact .inr (List.getElem_mem hl)
    · simp at step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.concat_u32_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step
      subst step; exact inv
  · intro t ht
    dsimp only at ht
    rw [e0] at ht; exact .inl ht

/-- **`term_results`**: every node it lists is the leaf of a `Term`-typed value. -/
theorem termResults_typed {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {br : Slice (Std.U32 × alloc.vec.Vec Std.U32)} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.term_results ar f br = ok out) : ∀ t ∈ out.val, TermLeaf f ar t := by
  unfold certcheck_mach.path_check.term_results certcheck_mach.path_check.term_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.term_results_loop.body ar f br y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, TermLeaf f ar t) (fun y => ∀ t ∈ y.val, TermLeaf f ar t) ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_results_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨x, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨tv, htv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      subst step
      intro t ht
      rcases concat_u32_mem ho1 t ht with ht | ht
      · exact inv t (by simpa [BeamcProofs.Ssa.deref_val] using ht)
      · exact term_vals_of_typed htv t (by simpa [BeamcProofs.Ssa.deref_val] using ht)
    · simp at step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_results_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨x, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨tv, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step
      subst step; exact inv
  · intro t ht; simp at ht

/-! ## The list along the walk -/

theorem loop0_termRes {ps : certcheck_mach.path_check.P} {step : Std.U32} {j : Std.Usize}
    {v0 : alloc.vec.Vec Std.U32} {out : _}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step v0 j = ok out) :
    out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.term_res := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop0.body ps step y.1 y.2)
    (fun _ => True)
    (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.term_res) ?_ ?_ _ _ trivial h
  · intros; trivial
  · rintro ⟨vs, jj⟩ y - step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    try dsimp only at step0
    split at step0
    · obtain ⟨⟨i1, v⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      obtain ⟨vs1, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      obtain ⟨j1, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      simp at step0
    · have e := Result.ok_injective step0
      injection e with e
      subst e; rfl

/-- **An accepted event keeps the list of `Term`-typed paired results.** -/
theorem tgtEvent_termRes {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ps1.term_res = ps.term_res := by
  cases ev with
  | Barrier step op imm args =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, v10a, vmv, vps, vsd, vals⟩ with h0
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have ht := loop0_termRes h0
      dsimp only at ht
      peel_bind h
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, -⟩ := e
        exact ht
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, -⟩ := e
        exact ht
    · ok_inj h
      exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl)
  | Gc _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    try simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | End _ e =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Bad x =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl

theorem walkRun_termRes {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) : ps.term_res = ps0.term_res := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ he ih => exact (tgtEvent_termRes he).trans ih

/-- The path's `Term`-typed paired results are such leaves at every state of the walk. -/
theorem termRes_at {World : Type} (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    ∀ t ∈ psT.term_res.val, TermLeaf X.f y.1 t := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, hal, hpr, htr, hbf, hw⟩ := ht
  intro t ht
  rw [walkRun_termRes hw] at ht
  exact (termResults_typed htr t ht).mono (walkRun_grow R gcG (barGrows gcG) hw hy).1

/-- **A barrier's term facts** (`finish_barrier`'s appended terms): each is a result, and a new `Fresh` node
or the leaf of a `Term`-typed value. -/
theorem barTerms_at {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState} {ps : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step : Std.U32} {vals res terms : alloc.vec.Vec Std.U32}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2)
    (tr : ∀ t ∈ ps.term_res.val, TermLeaf f ar t)
    (resNodes : ∀ y ∈ (alloc.vec.Vec.deref res).val, (∃ k, ar1.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[y.val]? = some (.Val k)) :
    ∀ t ∈ (alloc.vec.Vec.deref terms).val, t ∈ (alloc.vec.Vec.deref res).val ∧
      ((∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∨ TermLeaf f ar1 t) := by
  obtain ⟨-, l1, tsub, -, i, ss, nres, t0, -, -, -, h0, -, -, hts⟩ := bp
  intro t ht
  refine ⟨tsub t ht, ?_⟩
  obtain ⟨op, imm, hts⟩ := hts
  rcases BeamcProofs.CertCheck.TgtBarrier.barrierTerms_cases hts with hts | hts | hts
  · rw [BeamcProofs.Ssa.deref_val, hts] at ht; cases ht
  · have hm := termSubsetPaired_shape hts t (by simpa [BeamcProofs.Ssa.deref_val] using ht)
    rw [loop0_termRes h0] at hm
    exact .inr ((tr t (by simpa [BeamcProofs.Ssa.deref_val] using hm)).mono l1.1)
  rcases termSubset_shape hts t (by simpa [BeamcProofs.Ssa.deref_val] using ht) with hn | hm
  · rcases resNodes t (tsub t ht) with h | ⟨k, hk⟩
    · exact .inl h
    · exact absurd hk (hn k)
  · rw [loop0_termRes h0] at hm
    exact .inr ((tr t (by simpa [BeamcProofs.Ssa.deref_val] using hm)).mono l1.1)

end BeamcProofs.CertCheck.BarTerms
