import BeamcProofs.Ssa.VerifyDomUses
import BeamcProofs.Ssa.VerifyWF

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt

/-- All the operands of an instruction pass the verifier's numeric dominance checks. -/
def InstrUsesOK (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo) (b i : Std.Usize)
    (ins : ssa.SsaInstr) : Prop :=
  ∃ uses base seg node,
    ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
    alloc.vec.Vec.index_usize g.base b = ok base ∧
    ssa.verify.SegGraph.seg_of g b i = ok seg ∧ base + seg = ok node ∧
    ∀ v ∈ uses.val, CheckedUse d v node (UScalar.hcast .I64 i)

/-- All the operands of a terminator pass at the end of its final segment. -/
def TermUsesOK (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo) (b : Std.Usize)
    (blk : ssa.SsaBlock) : Prop :=
  ∃ uses node,
    ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
    ssa.verify.term_node g blk b = ok node ∧
    ∀ v ∈ uses.val, CheckedUse d v node (UScalar.hcast .I64 (alloc.vec.Vec.len blk.instrs))

theorem check_instr_uses_sound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (d : ssa.verify.DomInfo) (b i : Std.Usize) (hb : b.val < f.blocks.val.length)
    (hi : i.val < f.blocks.val[b.val].instrs.val.length)
    (h : ssa.verify.check_instr_uses f g d b i = ok 0#u8) :
    InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val] := by
  unfold ssa.verify.check_instr_uses at h
  rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hblk
  rw [bind_eq_ok] at h; obtain ⟨ins, hins, h⟩ := h
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hins
  rw [bind_eq_ok] at h; obtain ⟨uses, huses, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨base, hbase, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨seg, hseg, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨node, hnode, h⟩ := h
  simp only [lift, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨e, he, h⟩ := h
  split at h
  · rename_i hne
    simp at h
    exact (ne_ok_false hne h).elim
  · rename_i heq
    rw [eq_of_not_ne heq] at he
    refine ⟨uses, base, seg, node, huses, ?_, hseg, hnode, ?_⟩
    · rwa [alloc.vec.Vec.index_slice_index] at hbase
    · simpa only [deref_val] using check_uses_sound d (alloc.vec.Vec.deref uses) _ _ he

theorem check_block_uses_sound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (d : ssa.verify.DomInfo) (b : Std.Usize) (hb : b.val < f.blocks.val.length)
    (h : ssa.verify.check_block_uses f g d b = ok 0#u8) :
    TermUsesOK g d b f.blocks.val[b.val] ∧
      ∀ i (hi : i.val < f.blocks.val[b.val].instrs.val.length),
        InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val] := by
  unfold ssa.verify.check_block_uses at h
  rw [bind_eq_ok] at h; obtain ⟨r, hr, h⟩ := h
  have hloop : r = (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
      f.blocks, f.val_types, r.2.2.2.2.2.2.2.2.2) ∧
      (r.2.2.2.2.2.2.2.2.2 = 0#u8 →
        ∀ i (hi : i.val < f.blocks.val[b.val].instrs.val.length),
          InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val]) := by
    unfold ssa.verify.check_block_uses_loop at hr
    rw [c_ok] at hr
    refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => f.blocks.val[b.val].instrs.val.length - z.2.val)
      (fun z => z.1 = 0#u8 → ∀ i (hi : i.val < f.blocks.val[b.val].instrs.val.length),
        i.val < z.2.val → InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val])
      (fun r => r = (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
        f.blocks, f.val_types, r.2.2.2.2.2.2.2.2.2) ∧ (r.2.2.2.2.2.2.2.2.2 = 0#u8 →
        ∀ i (hi : i.val < f.blocks.val[b.val].instrs.val.length),
          InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val]))
      ?_ _ _ (fun _ _ _ hlt => by simp at hlt) hr
    rintro ⟨e, k⟩ hinv
    simp only at hinv
    constructor
    · intro y hy
      simp only [ssa.verify.check_block_uses_loop.body] at hy
      rw [bind_eq_ok] at hy; obtain ⟨blk, hblk, hy⟩ := hy
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hblk
      split at hy
      · simp [bind_eq_ok] at hy
      · rename_i hge
        simp at hy
        subst y
        refine ⟨rfl, fun h0 i hi => hinv h0 i hi ?_⟩
        simp at hge
        scalar_tac
    · intro x' hx'
      simp only [ssa.verify.check_block_uses_loop.body] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨blk, hblk, hx'⟩ := hx'
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hblk
      split at hx'
      · rename_i hlt
        have hk : k.val < f.blocks.val[b.val].instrs.val.length := by
          simp at hlt
          scalar_tac
        rw [bind_eq_ok] at hx'; obtain ⟨e', he', hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨k', hk', hx'⟩ := hx'
        simp at hx'
        subst x'
        have hnext := add1_ok _ _ hk'
        refine ⟨fun h0 i hi hik => ?_, by simp only; omega⟩
        have he0 : e = 0#u8 := by
          split at he'
          · rename_i he
            simpa only [c_ok] using he
          · have heq : e = e' := by simpa using he'
            exact heq.trans h0
        by_cases hik' : i = k
        · subst i
          simp only [c_ok, he0, ↓reduceIte] at he'
          exact check_instr_uses_sound f g d b k hb hk (he'.trans (congrArg ok h0))
        · have hval : i.val ≠ k.val := fun heq => hik' (UScalar.eq_of_val_eq heq)
          exact hinv he0 i hi (by simp only at hik; omega)
      · simp at hx'
  obtain ⟨hr, hinstr⟩ := hloop
  obtain ⟨fi, mi, fa, ar, cc, pt, rt, bl, vt, e⟩ := r
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hr
  simp only at hinstr
  change (if (e != ssa.verify.VERIFY_OK) = true then ok e else _) = ok 0#u8 at h
  split at h
  · rename_i hne
    simp at h
    exact (ne_ok_false hne h).elim
  · rename_i he
    refine ⟨?_, hinstr (eq_of_not_ne he)⟩
    rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hblk
    rw [bind_eq_ok] at h; obtain ⟨uses, huses, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨node, hnode, h⟩ := h
    simp only [lift, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨e', he', h⟩ := h
    split at h
    · rename_i hne
      simp at h
      exact (ne_ok_false hne h).elim
    · rename_i heq
      rw [eq_of_not_ne heq] at he'
      refine ⟨uses, node, huses, hnode, ?_⟩
      simpa only [deref_val] using check_uses_sound d (alloc.vec.Vec.deref uses) _ _ he'

end BeamcProofs.Ssa
