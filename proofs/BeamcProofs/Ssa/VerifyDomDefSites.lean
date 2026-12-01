import BeamcProofs.Ssa.VerifyDomDefTable

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def DefinitionPosition (ins : ssa.SsaInstr) (i : Std.Usize) (base segment node : Std.U32)
    (pos : Std.I64) : Prop :=
  (ssa.verify.instr_edge ins = ok none ∧ base + segment = ok node ∧ pos = UScalar.hcast .I64 i) ∨
  (∃ target current, ssa.verify.instr_edge ins = ok (some target) ∧
    base + segment = ok current ∧ current + 1#u32 = ok node ∧ pos = (-1)#i64)

/-- A table row originates at a real block parameter or an instruction destination.
An instruction with a failure edge defines results at the start of the success segment. -/
inductive SsaDefSite (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (v : Nat) (node : Std.U32) (pos : Std.I64) : Prop where
  | parameter (b : Std.Usize) (blk : ssa.SsaBlock)
      (hblock : alloc.vec.Vec.index_usize f.blocks b = ok blk)
      (hbase : alloc.vec.Vec.index_usize g.base b = ok node)
      (hval : ∃ val ∈ blk.params.val, val.val = v)
      (hpos : pos = (-1)#i64)
  | destination (b i : Std.Usize) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr)
      (base segment : Std.U32) (values : alloc.vec.Vec ssa.ValId)
      (hblock : alloc.vec.Vec.index_usize f.blocks b = ok blk)
      (hinstr : alloc.vec.Vec.index_usize blk.instrs i = ok ins)
      (hbase : alloc.vec.Vec.index_usize g.base b = ok base)
      (hsegment : ssa.verify.SegGraph.seg_of g b i = ok segment)
      (hdefs : ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok values)
      (hval : ∃ val ∈ values.val, val.val = v)
      (hpos : DefinitionPosition ins i base segment node pos)

theorem def_instr_sound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (before after : ssa.verify.Defs) (b i : Std.Usize)
    (ht : DefTableSound before (SsaDefSite f g))
    (h : ssa.verify.def_instr f g before b i = ok (true, after)) :
    DefTableSound after (SsaDefSite f g) := by
  unfold ssa.verify.def_instr at h
  rw [bind_eq_ok] at h; obtain ⟨blk, hb, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ins, hi, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨defs, hv, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨segment, hs, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ins', hi', h⟩ := h
  have heq := Result.ok_injective (hi'.symm.trans hi)
  subst ins'
  rw [bind_eq_ok] at h; obtain ⟨edge, he, h⟩ := h
  rw [alloc.vec.Vec.index_slice_index] at hb hi
  cases edge with
  | none =>
    change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
    rw [bind_eq_ok] at h; obtain ⟨base, hbase, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨node, hn, h⟩ := h
    simp only [lift, bind_ok] at h
    rw [alloc.vec.Vec.index_slice_index] at hbase
    apply set_defs_sound _ _ (SsaDefSite f g) _ _ _ ht _ h
    intro val hm
    exact .destination b i blk ins base segment defs hb hi hbase hs hv
      ⟨val, by simpa only [deref_val] using hm, rfl⟩
      (Or.inl ⟨he, hn, rfl⟩)
  | some tgt =>
    change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
    rw [bind_eq_ok] at h; obtain ⟨base, hbase, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨current, hc, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨node, hn, h⟩ := h
    rw [alloc.vec.Vec.index_slice_index] at hbase
    apply set_defs_sound _ _ (SsaDefSite f g) _ _ _ ht _ h
    intro val hm
    exact .destination b i blk ins base segment defs hb hi hbase hs hv
      ⟨val, by simpa only [deref_val] using hm, rfl⟩
      (Or.inr ⟨tgt, current, he, hc, hn, rfl⟩)

end BeamcProofs.Ssa
