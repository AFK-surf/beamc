import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.SubstState
import BeamcProofs.CertCheck.LoopSamples
import BeamcProofs.CertCheck.BootRun

/-! # The tgt walk's barrier event, read off its acceptance (LV, `BAR-TERMS-FRESH`)

`tgt_event` on a `Barrier` makes the barrier's results (`tgt_event_loop1`: the paired source values'
`Val` nodes when the pairing gave them, else new `Fresh` nodes), picks the term facts among them
(`term_subset`) and runs `finish_barrier` on the grown arena. P1's barrier walk
(`BarrierSorted`) takes those pieces: the growth with the state fixed (for `cohAt_grow_pin`, whose new nodes are
`Fresh`), the accepted `finish_barrier`, and the term facts being results (`termsRes`: `Fresh` or
the paired `Val`s).

* `loop1_spec`: `tgt_event_loop1` grows the arena, every node it adds is `Fresh`, and every result is
  a paired value (`vals`) or one of the new nodes.
* `barrierTerms_sub`: the term facts are among the results (none at a barrier whose row raised).
* `tgtEvent_barrier`: an accepted `Barrier` event, unfolded into those three pieces.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.TgtBarrier

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; injection h' with e; subst e)
    | (simp at $h:ident))

local macro "okp " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1; subst e2))

/-- The invariant of `tgt_event_loop1` from arena `ar0`. -/
def L1Inv (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (vals : List Std.U32)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (res : List Std.U32) : Prop :=
  ar0.nodes.val <+: ar.nodes.val ∧ (ar0.overflow = true → ar.overflow = true) ∧
  (ar.overflow = false → ∀ x n, ar0.nodes.val.length ≤ x → ar.nodes.val[x]? = some n →
    ∃ k, n = .Fresh k) ∧
  ∀ t ∈ res, t ∈ vals ∨
    (ar.overflow = false → ar0.nodes.val.length ≤ t.val ∧ t.val < ar.nodes.val.length)

theorem l1Inv_fresh {ar0 ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {vals res : List Std.U32}
    {id : Std.U32} (inv : L1Inv ar0 vals ar res)
    (hf : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) :
    L1Inv ar0 vals ar' (res ++ [id]) := by
  obtain ⟨pre, ovf, fr, mem⟩ := inv
  obtain ⟨pre', ovf', hid⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
  refine ⟨pre.trans pre', fun h => ovf' (ovf h), fun ho x n hx hn => ?_, fun t ht => ?_⟩
  · obtain ⟨-, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf ho
    rw [hnodes] at hn
    have ho0 : ar.overflow = false := by
      cases h : ar.overflow
      · rfl
      · rw [ovf' h] at ho; cases ho
    rcases Nat.lt_or_ge x ar.nodes.val.length with hl | hl
    · rw [List.getElem?_append_left hl] at hn
      exact fr ho0 x n hx hn
    · rw [List.getElem?_append_right hl] at hn
      have : x - ar.nodes.val.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hn).1
        simp at this; omega
      rw [this] at hn
      simp at hn
      exact ⟨_, hn.symm⟩
  · have ho0 : ar'.overflow = false → ar.overflow = false := by
      intro ho; cases h : ar.overflow
      · rfl
      · rw [ovf' h] at ho; cases ho
    rcases List.mem_append.mp ht with ht | ht
    · rcases mem t ht with h | h
      · exact .inl h
      · exact .inr fun ho => by
          obtain ⟨h1, h2⟩ := h (ho0 ho)
          exact ⟨h1, lt_of_lt_of_le h2 pre'.length_le⟩
    · simp only [List.mem_singleton] at ht
      subst ht
      refine .inr fun ho => ?_
      obtain ⟨hid', hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf ho
      rw [hid', hnodes]
      exact ⟨pre.length_le, by simp⟩

theorem l1Inv_val {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena} {vals res : List Std.U32} {t : Std.U32}
    (inv : L1Inv ar0 vals ar res) (ht : t ∈ vals) : L1Inv ar0 vals ar (res ++ [t]) := by
  obtain ⟨pre, ovf, fr, mem⟩ := inv
  refine ⟨pre, ovf, fr, fun u hu => ?_⟩
  rcases List.mem_append.mp hu with hu | hu
  · exact mem u hu
  · simp only [List.mem_singleton] at hu; subst hu; exact .inl ht

/-- **`tgt_event_loop1`**: the arena grows, its new nodes are `Fresh`, each result is a paired value
or a new node. -/
theorem loop1_spec {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {nres r : Std.Usize}
    {res0 vals res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres res0 vals r = ok (ar', res))
    (h0 : res0.val = []) :
    L1Inv ar vals.val ar' res.val := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop1.body nres vals y.1 y.2.1 y.2.2)
    (fun y => L1Inv ar vals.val y.1 y.2.1.val)
    (fun y => L1Inv ar vals.val y.1 y.2.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, res1, r1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨ar2, res2⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      dsimp only
      split at h2
      · obtain ⟨x, hx, h2⟩ := (bind_eq_ok _ _ _).mp h2
        obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
        okp h2
        obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv2]
        exact l1Inv_val inv (List.getElem_mem hl)
      · obtain ⟨⟨id, ar3⟩, hf, h2⟩ := (bind_eq_ok _ _ _).mp h2
        obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
        okp h2
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv2]
        exact l1Inv_fresh inv hf
    · okc step
  · rintro ⟨ar1, res1, r1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨ar2, res2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv
  · refine ⟨List.prefix_refl _, id, fun _ x n hx hn => ?_, fun t ht => ?_⟩
    · dsimp only at hn hx; have := (List.getElem?_eq_some_iff.mp hn).1; omega
    · dsimp only at ht; rw [h0] at ht; cases ht

/-- The shape invariant of `tgt_event_loop1`: with as many paired values as results, the results
so far are the first `r` paired values; otherwise every result is a new node. -/
def L1Shape (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (nres : Std.Usize) (vals : alloc.vec.Vec Std.U32)
    (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) : Prop :=
  ar0.nodes.val <+: y.1.nodes.val ∧ y.2.2.val ≤ nres.val ∧
  (vals.val.length = nres.val → y.2.1.val = vals.val.take y.2.2.val) ∧
  (vals.val.length ≠ nres.val → ∀ t ∈ y.2.1.val, y.1.overflow = false →
    ar0.nodes.val.length ≤ t.val ∧ t.val < y.1.nodes.val.length) ∧
  (vals.val.length ≠ nres.val → y.1.overflow = false → y.2.1.val.Nodup)

/-- **`tgt_event_loop1`'s results**: the paired values themselves (as many as results), or only
new nodes. -/
theorem loop1_shape {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {nres : Std.Usize}
    {vals res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new Std.U32) vals 0#usize =
      ok (ar', res)) :
    res.val = vals.val ∨ ((∀ t ∈ res.val, ar'.overflow = false →
      ar.nodes.val.length ≤ t.val ∧ t.val < ar'.nodes.val.length) ∧
      (ar'.overflow = false → res.val.Nodup)) := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop1.body nres vals y.1 y.2.1 y.2.2)
    (fun y => L1Shape ar nres vals y)
    (fun y => y.2.val = vals.val ∨ ((∀ t ∈ y.2.val, y.1.overflow = false →
      ar.nodes.val.length ≤ t.val ∧ t.val < y.1.nodes.val.length) ∧
      (y.1.overflow = false → y.2.val.Nodup)))
    ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, res1, r1⟩ y ⟨hpre, hle, hv, hf, hnd⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    try dsimp only at step hpre hle hv hf hnd
    split at step
    · rename_i hlt
      have hlt' : r1.val < nres.val := by simpa using hlt
      obtain ⟨⟨ar2, res2⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r2, hr2, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      have er := BeamcProofs.Ssa.add1_ok _ _ hr2
      split at h2
      · rename_i heq
        obtain ⟨x, hx, h2⟩ := (bind_eq_ok _ _ _).mp h2
        obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
        okp h2
        obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        have heq' : vals.val.length = nres.val := by
          have := congrArg (·.val) heq
          simpa [alloc.vec.Vec.len] using this
        refine ⟨hpre, (show r2.val ≤ nres.val by omega), fun _ => ?_, fun hne => absurd heq' hne,
          fun hne => absurd heq' hne⟩
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, hv heq', er, List.take_succ,
          List.getElem?_eq_getElem hl]
        rfl
      · rename_i hne
        obtain ⟨⟨id, ar3⟩, hfr, h2⟩ := (bind_eq_ok _ _ _).mp h2
        obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
        okp h2
        have hne' : vals.val.length ≠ nres.val := by
          intro e; apply hne
          exact UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using e)
        obtain ⟨pre', ovf', -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hfr
        have ho1' : ar3.overflow = false → ar1.overflow = false := fun ho => by
          cases hh : ar1.overflow
          · rfl
          · rw [ovf' hh] at ho; cases ho
        refine ⟨hpre.trans pre', (show r2.val ≤ nres.val by omega), fun e => absurd e hne', fun _ t ht ho => ?_,
          fun _ ho => ?_⟩
        rotate_left
        · rw [BeamcProofs.Ssa.push_ok _ _ _ hv2]
          obtain ⟨hid, -⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hfr ho
          refine List.nodup_append.mpr ⟨hnd hne' (ho1' ho), List.nodup_singleton _, ?_⟩
          intro x hx z hz
          simp only [List.mem_singleton] at hz
          subst hz
          intro e
          subst e
          have := (hf hne' x hx (ho1' ho)).2
          omega
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv2] at ht
        have ho1 : ar1.overflow = false := ho1' ho
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨h1, h2⟩ := hf hne' t ht ho1
          exact ⟨h1, lt_of_lt_of_le h2 pre'.length_le⟩
        · simp only [List.mem_singleton] at ht
          subst ht
          obtain ⟨hid, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hfr ho
          rw [hid, hnodes]
          exact ⟨hpre.length_le, by simp⟩
    · okc step
  · rintro ⟨ar1, res1, r1⟩ y ⟨-, hle, hv, hf, hnd⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    try dsimp only at step hle hv hf hnd
    split at step
    · obtain ⟨⟨ar2, res2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · rename_i hge
      okc step
      have hr : r1.val = nres.val := by
        have : ¬ r1.val < nres.val := by simpa using hge
        omega
      by_cases hl : vals.val.length = nres.val
      · left
        rw [hv hl, hr, ← hl, List.take_length]
      · exact .inr ⟨hf hl, hnd hl⟩
  · refine ⟨List.prefix_refl _, by simp, fun _ => by simp, fun _ t ht => by simp at ht,
      fun _ _ => by simp⟩

/-- **`term_subset`'s facts are among the results.** -/
theorem termSubset_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {res term_res : Slice Std.U32}
    {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.term_subset ar res term_res = ok out) :
    ∀ t ∈ out.val, t ∈ res.val := by
  unfold certcheck_mach.path_check.term_subset certcheck_mach.path_check.term_subset_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.term_subset_loop.body ar res term_res y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, t ∈ res.val)
    (fun y => ∀ t ∈ y.val, t ∈ res.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      have hxm : x ∈ res.val := by
        obtain ⟨hl, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hx
        exact List.getElem_mem hl
      obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨isv, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      have ho : o1.val = o.val ∨ o1.val = o.val ++ [x] := by
        split at ho1
        · obtain ⟨b, -, ho1⟩ := (bind_eq_ok _ _ _).mp ho1
          split at ho1
          · exact .inr (BeamcProofs.Ssa.push_ok _ _ _ ho1)
          · have e := Result.ok_injective ho1; subst e; exact .inl rfl
        · exact .inr (BeamcProofs.Ssa.push_ok _ _ _ ho1)
      intro t ht
      rcases ho with ho | ho <;> rw [ho] at ht
      · exact inv t ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact inv t ht
        · simp only [List.mem_singleton] at ht; subst ht; exact hxm
    · okc step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨isv, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv
  · intro t ht; simp at ht

/-- **`term_subset_paired`'s facts are among the results.** -/
theorem termSubsetPaired_sub {res term_res : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.term_subset_paired res term_res = ok out) :
    ∀ t ∈ out.val, t ∈ res.val := by
  unfold certcheck_mach.path_check.term_subset_paired certcheck_mach.path_check.term_subset_paired_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.term_subset_paired_loop.body res term_res y.1 y.2)
    (fun y => ∀ t ∈ y.1.val, t ∈ res.val)
    (fun y => ∀ t ∈ y.val, t ∈ res.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_paired_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      have hxm : x ∈ res.val := by
        obtain ⟨hl, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hx
        exact List.getElem_mem hl
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      have ho : o1.val = o.val ∨ o1.val = o.val ++ [x] := by
        split at ho1
        · exact .inr (BeamcProofs.Ssa.push_ok _ _ _ ho1)
        · have e := Result.ok_injective ho1; subst e; exact .inl rfl
      intro t ht
      rcases ho with ho | ho <;> rw [ho] at ht
      · exact inv t ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact inv t ht
        · simp only [List.mem_singleton] at ht; subst ht; exact hxm
    · okc step
  · rintro ⟨o, i⟩ y inv step
    unfold certcheck_mach.path_check.term_subset_paired_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv
  · intro t ht; simp at ht

/-- A barrier's term facts (`barrier_terms`): none (the path's row raised there, or the barrier is a
`MapGetElements` call), `term_subset_paired`'s (all results paired), or `term_subset`'s (unpaired). -/
theorem barrierTerms_cases {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {bar_res : Slice (Std.U32 × alloc.vec.Vec Std.U32)}
    {step op : Std.U32} {imm : Slice Std.U64} {res term_res : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.barrier_terms ar bar_res step op imm res term_res = ok out) :
    out.val = [] ∨ certcheck_mach.path_check.term_subset_paired res term_res = ok out ∨
      certcheck_mach.path_check.term_subset ar res term_res = ok out := by
  unfold certcheck_mach.path_check.barrier_terms at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; subst e; exact .inl rfl
  · split at h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; subst e; exact .inl rfl
        · obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · exact .inr (.inl h)
          · exact .inr (.inr h)
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- **A barrier's term facts are among its results.** -/
theorem barrierTerms_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {bar_res : Slice (Std.U32 × alloc.vec.Vec Std.U32)}
    {step op : Std.U32} {imm : Slice Std.U64} {res term_res : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.barrier_terms ar bar_res step op imm res term_res = ok out) :
    ∀ t ∈ out.val, t ∈ res.val := by
  rcases barrierTerms_cases h with h | h | h
  · intro t ht; rw [h] at ht; cases ht
  · exact termSubsetPaired_sub h
  · exact termSubset_sub h

/-- For a `MapGetElements` barrier (`op = B_PRIM`, `imm[0] = 11`), `barrier_terms` returns `[]`. -/
theorem barrierTerms_mapGet_empty {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {bar_res : Slice (Std.U32 × alloc.vec.Vec Std.U32)} {step op : Std.U32} {imm : Slice Std.U64}
    {res term_res : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.barrier_terms ar bar_res step op imm res term_res = ok out)
    (hop : op = certcheck_mach.path_check.B_PRIM) (hi : imm.val[0]? = some 11#u64) : out.val = [] := by
  unfold certcheck_mach.path_check.barrier_terms at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; subst e; rfl
  · rw [if_pos hop] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hne : b1 = false := by
      unfold core.slice.Slice.is_empty at hb1
      have hlen : 0 < imm.val.length := (List.getElem?_eq_some_iff.mp hi).1
      cases hb1
      simp only [List.isEmpty_iff, Bool.false_eq_true]
      intro he; simp [he] at hlen
    subst hne
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have h11 : i1 = 11#u64 := by
      simp only [Slice.index_usize, Slice.getElem?_val] at hi1
      obtain ⟨hle, heq⟩ := (BeamcProofs.Ssa.vidx_ok _ _ _ hi1)
      rw [List.getElem?_eq_getElem hle] at hi
      exact heq.trans (Option.some.inj hi)
    subst h11
    simp only [↓reduceIte, Result.ok.injEq] at h
    subst h; rfl

/-- **`tgt_event_loop0`**: the paired values of the barrier at `step` are the last `bar_res` entry
for it (none: empty). -/
theorem loop0_vals {ps : certcheck_mach.path_check.P} {step : Std.U32} {j : Std.Usize}
    {v0 : alloc.vec.Vec Std.U32} {out : _}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step v0 j = ok out)
    (h0 : v0.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = v0) :
    out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val = [] ∨
      ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop0.body ps step y.1 y.2)
    (fun y => y.1.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = y.1)
    (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val = [] ∨
      ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ?_ ?_ _ _ h0 h
  · rintro ⟨vs, jj⟩ y inv step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    try dsimp only at step0 inv
    split at step0
    · obtain ⟨⟨i1, v⟩, hv, step0⟩ := (bind_eq_ok _ _ _).mp step0
      obtain ⟨vs1, hvs1, step0⟩ := (bind_eq_ok _ _ _).mp step0
      obtain ⟨j1, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      okc step0
      dsimp only
      split at hvs1
      · rename_i heq
        rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hvs1
        have e := Result.ok_injective hvs1; subst e
        obtain ⟨hl, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hv
        exact .inr ⟨_, List.getElem_mem hl, by rw [← he]; exact heq, by rw [← he]⟩
      · have e := Result.ok_injective hvs1; subst e; exact inv
    · okc step0
  · rintro ⟨vs, jj⟩ y inv step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    try dsimp only at step0 inv
    split at step0
    · obtain ⟨⟨i1, v⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      obtain ⟨vs1, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      obtain ⟨j1, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
      okc step0
    · okc step0; exact inv

/-- **An accepted `Barrier` event of the tgt walk**, unfolded for `cohAtP_grow_pin` and
the collecting barrier walk: the results `res` (paired values `vals` of the barrier's `bar_res` entry, or
new `Fresh` nodes of the grown arena `ar1`), the term facts among them, `finish_barrier` accepted on
`ar1`; the state after is `finish_barrier`'s. -/
theorem tgtEvent_barrier {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step : Std.U32} {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (vals : alloc.vec.Vec Std.U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (res terms : alloc.vec.Vec Std.U32),
      (vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) ∧
      L1Inv ar vals.val ar1 res.val ∧ (∀ t ∈ terms.val, t ∈ (alloc.vec.Vec.deref res).val) ∧
      certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
        (alloc.vec.Vec.deref terms) cur = ok (true, ar2, st2, cur2) := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h
  peel_bind h
  peel_bind h
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, v10a, vmv, vps, vsd, vals⟩ with h0
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩ with h1
  change (Std.bind _ _) = _ at h
  peel_bind h
  change (Std.bind _ _) = _ at h
  peel_bind h as terms with ht
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
  change (if b = true then _ else _) = _ at h
  split at h
  · rename_i hb
    subst hb
    peel_bind h
    peel_bind h
    peel_bind h
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
      ok_inj h
      obtain ⟨-, rfl, rfl, -, rfl⟩ := h
      exact ⟨vals, ar1, res, terms, by simpa using loop0_vals h0 (.inl rfl), loop1_spec h1 rfl,
        barrierTerms_sub ht, hf⟩
    · peel_bind h; peel_bind h; peel_bind h; peel_bind h
      ok_inj h
      obtain ⟨-, rfl, rfl, -, rfl⟩ := h
      exact ⟨vals, ar1, res, terms, by simpa using loop0_vals h0 (.inl rfl), loop1_spec h1 rfl,
        barrierTerms_sub ht, hf⟩
  · ok_inj h
    exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

end BeamcProofs.CertCheck.TgtBarrier
