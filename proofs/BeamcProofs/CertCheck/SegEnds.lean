import BeamcProofs.CertCheck.SegprodLinkWalk

/-! # The end a call pushes is the one the checker reads at its step (SEG-ENDS, SEGPROD, P4)

The checker's walk reads a step's end with `certcheck_mach.end_of`: the last entry of `seg.ends` for
that step. The producer records at most one entry per step, in step order, and a later call only appends
(`SegprodTrace.EndsInv`, carried with the steps' calls `C` by `SegLink`). So the entry a call of `C`
pushed is the one `end_of` reads. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegEnds

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace

theorem callee_clone (c : opt_verify.seg.Callee) :
    opt_verify.seg.Callee.Insts.CoreCloneClone.clone c = ok c := by
  cases c <;> simp only [opt_verify.seg.Callee.Insts.CoreCloneClone.clone, lift,
    core.clone.impls.CloneU32.clone, bind_ok]

theorem end_clone (e : opt_verify.seg.SegEnd) :
    opt_verify.seg.SegEnd.Insts.CoreCloneClone.clone e = ok e := by
  cases e with
  | Edge b v =>
    simp only [opt_verify.seg.SegEnd.Insts.CoreCloneClone.clone, lift,
      core.clone.impls.CloneU32.clone, bind_ok]
    rw [clone_vec_id _ _ (fun _ => rfl), bind_ok]
  | Return v =>
    simp only [opt_verify.seg.SegEnd.Insts.CoreCloneClone.clone]
    rw [clone_vec_id _ _ (fun _ => rfl), bind_ok]
  | TailCall c i v =>
    simp only [opt_verify.seg.SegEnd.Insts.CoreCloneClone.clone, callee_clone, bind_ok]
    rw [clone_vec_id _ _ (fun _ => rfl), bind_ok, clone_vec_id _ _ (fun _ => rfl), bind_ok]
  | Raise a b =>
    simp only [opt_verify.seg.SegEnd.Insts.CoreCloneClone.clone, lift,
      core.clone.impls.CloneU32.clone, bind_ok]
  | Unreachable => rfl

theorem vec_get {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e, List.getElem?_eq_getElem h]

theorem next_index {n i : Usize} (h : i.val < n.val) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hn : n.val ≤ Usize.max := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have hle : i.val + (1#usize).val ≤ Usize.max := by omega
  obtain ⟨j, hj, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := i) (y := 1#usize) hle)
  exact ⟨j, hj, by simpa using hv⟩

/-- **`end_of` reads the entry of its step**: with the entries in increasing step order there is
only one. -/
theorem end_of_entry {s : opt_verify.seg.Segment} {j : U32} {e : opt_verify.seg.SegEnd}
    (h : (j, e) ∈ s.ends.val) (hs : s.ends.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    certcheck_mach.end_of s j = ok (some e) := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp h
  have hlen : (alloc.vec.Vec.len s.ends).val = s.ends.val.length := by simp
  -- another entry is of another step
  have other : ∀ i (hi : i < s.ends.val.length), i ≠ k → s.ends.val[i].1 ≠ j := by
    intro i hi hne he
    have hp := List.pairwise_iff_getElem.mp hs
    have hj : s.ends.val[k].1 = j := by rw [hke]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : s.ends.val[i].1.val < s.ends.val[k].1.val := hp i k hi hk hlt
      rw [he, hj] at this
      omega
    · have : s.ends.val[k].1.val < s.ends.val[i].1.val := hp k i hk hi hlt
      rw [he, hj] at this
      omega
  have main : ∀ (n : Nat) (out : Option opt_verify.seg.SegEnd) (i : Usize),
      s.ends.val.length - i.val = n → (k < i.val → out = some e) →
      loop (fun (x : Option opt_verify.seg.SegEnd × Usize) =>
        certcheck_mach.end_of_loop.body s j x.1 x.2) (out, i) = ok (some e) := by
    intro n
    induction n with
    | zero =>
      intro out i hn ho
      rw [loop.eq_1]
      have hge : ¬ i < alloc.vec.Vec.len s.ends := by
        intro hc
        have : i.val < (alloc.vec.Vec.len s.ends).val := hc
        omega
      have hb : certcheck_mach.end_of_loop.body s j out i = ok (done out) := by
        unfold certcheck_mach.end_of_loop.body
        try simp only
        rw [if_neg hge]
      simp only [hb, bind_ok]
      rw [ho (by omega)]
    | succ n ih =>
      intro out i hn ho
      have hi : i.val < s.ends.val.length := by omega
      have hlt : i < alloc.vec.Vec.len s.ends := by
        show i.val < (alloc.vec.Vec.len s.ends).val
        omega
      obtain ⟨i', hi', hv⟩ := next_index (n := alloc.vec.Vec.len s.ends) hlt
      have hb : ∃ out', certcheck_mach.end_of_loop.body s j out i = ok (cont (out', i')) ∧
          (k < i'.val → out' = some e) := by
        unfold certcheck_mach.end_of_loop.body
        try simp only
        obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ y, s.ends.val[i.val] = y := ⟨_, rfl⟩
        have hget := (vec_get s.ends i hi).trans (congrArg Result.ok hy)
        rw [if_pos hlt, hget, bind_ok]
        by_cases hik : i.val = k
        · have hx : s.ends.val[i.val] = (j, e) := by
            simp only [hik]
            exact hke
          obtain ⟨e1, e2⟩ := Prod.mk.inj (hy.symm.trans hx)
          simp only [uncurry_eq, e1, e2, ↓reduceIte, end_clone, bind_ok, hi']
          exact ⟨_, rfl, fun _ => rfl⟩
        · have hne : y1 ≠ j := fun h1 => other i.val hi hik ((congrArg Prod.fst hy).trans h1)
          simp only [uncurry_eq, if_neg hne, bind_ok, hi']
          exact ⟨_, rfl, fun hlt' => ho (by omega)⟩
      obtain ⟨out', hb, ho'⟩ := hb
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      exact ih out' i' (by omega) ho'
  exact main _ none 0#usize rfl (fun h0 => absurd h0 (by simp))

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **SEG-ENDS, general form**: any end a call of the table left in the producer's state is the one
the checker reads at its step. -/
theorem end_of_call_mem {s : opt_verify.seg.Segment} {C : Nat → Option (Call mf sigs atoms)}
    (en : EndsInv C s.steps.val s.ends.val) {i : Nat} {c : Call mf sigs atoms} (hc : C i = some c)
    {j : U32} {e : opt_verify.seg.SegEnd} (h : (j, e) ∈ c.pA.ends.val) :
    certcheck_mach.end_of s j = ok (some e) :=
  end_of_entry ((en.calls i c hc).subset h) en.sorted

/-- **SEG-ENDS**: the end a call pushed at step `j` is the one the checker reads there. -/
theorem end_of_call {s : opt_verify.seg.Segment} {C : Nat → Option (Call mf sigs atoms)}
    (en : EndsInv C s.steps.val s.ends.val) {j : U32} {c : Call mf sigs atoms} (hc : C j.val = some c)
    {e : opt_verify.seg.SegEnd} (h : c.pA.ends.val = c.pB.ends.val ++ [(j, e)]) :
    certcheck_mach.end_of s j = ok (some e) :=
  end_of_call_mem en hc (by rw [h]; simp)

end BeamcProofs.CertCheck.SegEnds
