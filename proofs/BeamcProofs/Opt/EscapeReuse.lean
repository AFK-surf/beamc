import BeamcProofs.Opt.EscapeReuseInstr

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def HeapTupleAt (f : ssa.SsaFunction) (site : opt.cfg.DefSite) (b i : Std.U32)
    (arity : Std.Usize) (forbidden : Option ssa.ValId) : Prop :=
  site = .Instr b i ∧
  ∃ (hb : b.val < f.blocks.val.length) (hi : i.val < f.blocks.val[b.val].instrs.val.length)
    (dst : ssa.ValId) (elems : OperandBuffer),
    f.blocks.val[b.val].instrs.val[i.val] = .MakeTuple dst elems false ∧
    elems.val.length = arity.val ∧ ∀ x, forbidden = some x → x ∉ elems.val

theorem heap_tuple_sound (f : ssa.SsaFunction) (site : opt.cfg.DefSite) (b i : Std.U32)
    (arity : Std.Usize) (forbidden : Option ssa.ValId)
    (h : opt.escape.heap_tuple f site forbidden = ok (some (b, i, arity))) :
    HeapTupleAt f site b i arity forbidden := by
  cases site <;> simp only [opt.escape.heap_tuple, lift, bind_ok] at h
  all_goals try solve | simp at h
  case Instr block idx =>
    rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
    obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hblk
    rw [bind_eq_ok] at h; obtain ⟨ins, hins, h⟩ := h
    obtain ⟨hi, hs⟩ := vidx_ok _ _ _ hins
    simp only [cast_usize] at hb hi hs
    cases ins <;> try solve | change ok none = _ at h; simp at h
    case MakeTuple dst elems stack =>
      change (if stack = true then ok none else _) = ok (some (b, i, arity)) at h
      split at h
      · simp at h
      · rename_i hstack
        have hs0 : stack = false := by cases stack <;> simp_all
        subst stack
        have hshape : block = b ∧ idx = i ∧ alloc.vec.Vec.len elems = arity ∧
            (∀ x, forbidden = some x → x ∉ elems.val) := by
          cases forbidden with
          | none =>
            change ok (some (block, idx, alloc.vec.Vec.len elems)) = _ at h
            simpa using h
          | some v =>
            change Std.bind (opt.escape.has (alloc.vec.Vec.deref elems) v) _ = _ at h
            rw [bind_eq_ok] at h; obtain ⟨found, hf, h⟩ := h
            split at h
            · simp at h
            · rename_i hnot
              have hfalse : found = false := by cases found <;> simp_all
              rw [hfalse] at hf
              have ⟨hb', hi', ha⟩ : block = b ∧ idx = i ∧ alloc.vec.Vec.len elems = arity := by
                simpa using h
              refine ⟨hb', hi', ha, fun x hx => ?_⟩
              have hsame : v = x := Option.some.inj hx
              subst x
              simpa only [deref_val] using has_false _ _ hf
        obtain ⟨rfl, rfl, rfl, hf⟩ := hshape
        exact ⟨rfl, hb, hi, dst, elems, hs.symm, by simp, hf⟩

def ReuseOK (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (val dead_src : ssa.ValId) : Prop :=
  val ≠ dead_src ∧
  ∃ (hv : val.val < defs.val.length) (hd : dead_src.val < defs.val.length)
    (b src dst : Std.U32) (arity : Std.Usize),
    HeapTupleAt f defs.val[val.val] b dst arity (some dead_src) ∧
    HeapTupleAt f defs.val[dead_src.val] b src arity none ∧ src.val < dst.val ∧
    ∀ j (hj : j < f.blocks.val.length), ReuseBlockOK dead_src j b dst f.blocks.val[j]

/-- The source and replacement are same-sized heap tuples in one block. All source-operand
uses are projections or comparisons before the overwrite, and no terminator carries it. -/
theorem reuse_ok_sound (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (val dead_src : ssa.ValId)
    (h : opt.escape.reuse_ok f defs val dead_src = ok true) : ReuseOK f defs val dead_src := by
  unfold opt.escape.reuse_ok at h
  simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, lift, bind_ok] at h
  split at h
  · simp at h
  · rename_i hne
    have hdistinct : val ≠ dead_src := by simpa using hne
    split at h
    · simp at h
    · split at h
      · simp at h
      · rw [bind_eq_ok] at h; obtain ⟨dst_site, hdst_site, h⟩ := h
        obtain ⟨hv, hdst⟩ := sidx_ok _ _ _ hdst_site
        simp only [cast_usize] at hv hdst
        rw [bind_eq_ok] at h; obtain ⟨new_tuple, hnew, h⟩ := h
        cases new_tuple with
        | none => simp at h
        | some tup =>
          obtain ⟨b, dst, arity⟩ := tup
          change Std.bind (Slice.index_usize defs _) _ = ok true at h
          rw [bind_eq_ok] at h; obtain ⟨src_site, hsrc_site, h⟩ := h
          obtain ⟨hd, hsrc⟩ := sidx_ok _ _ _ hsrc_site
          simp only [cast_usize] at hd hsrc
          rw [bind_eq_ok] at h; obtain ⟨old_tuple, hold, h⟩ := h
          cases old_tuple with
          | none => simp at h
          | some tup =>
            obtain ⟨sb, src, sa⟩ := tup
            change (if (sa != arity) = true then ok false else _) = ok true at h
            split at h
            · simp at h
            · rename_i hsa
              have ha : sa = arity := UScalar.eq_of_val_eq (by simpa using hsa)
              subst sa
              split at h
              · simp at h
              · rename_i hsb
                have he : sb = b := UScalar.eq_of_val_eq (by simpa using hsb)
                subst sb
                split at h
                · simp at h
                · rename_i hge
                  have hlt : src.val < dst.val := by
                    have : ¬ dst.val ≤ src.val := by simpa using hge
                    omega
                  exact ⟨hdistinct, hv, hd, b, src, dst, arity,
                    hdst ▸ heap_tuple_sound _ _ _ _ _ _ hnew,
                    hsrc ▸ heap_tuple_sound _ _ _ _ _ _ hold, hlt,
                    reuse_reads_sound _ _ _ _ h⟩

end BeamcProofs.Opt.Escape
