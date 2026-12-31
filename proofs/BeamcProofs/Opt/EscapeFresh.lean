import BeamcProofs.Opt.EscapeChildren

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def FreshOperands (ins : ssa.SsaInstr) (children : List ssa.ValId) : Prop :=
  (∃ dst elems, ins = .MakeTuple dst elems false ∧ children = elems.val) ∨
  (∃ dst head tail, ins = .MakeCons dst head tail ∧ children = [head, tail])

def HeapChildren (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (v : ssa.ValId)
    (children : List ssa.ValId) : Prop :=
  ∃ (hv : v.val < defs.val.length) (b i : Std.U32)
    (hb : b.val < f.blocks.val.length) (hi : i.val < f.blocks.val[b.val].instrs.val.length),
    defs.val[v.val] = .Instr b i ∧ FreshOperands f.blocks.val[b.val].instrs.val[i.val] children

theorem add_tree_children_sound (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (fx : opt.facts.Facts) (fi : Std.Usize) (v : ssa.ValId) (work next : TreeWork)
    (h : opt.escape.add_tree_children f defs fx fi v work = ok (true, next)) :
    work.val <+: next.val ∧ ∃ children, HeapChildren f defs v children ∧
      ∀ child ∈ children, ImmediateOrQueued f defs fx fi next.val child := by
  unfold opt.escape.add_tree_children at h
  simp only [lift, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨site, hs, h⟩ := h
  obtain ⟨hv, hs⟩ := sidx_ok _ _ _ hs
  simp only [cast_usize] at hv hs
  cases site <;> try solve | simp at h
  case Instr b i _ =>
    rw [bind_eq_ok] at h; obtain ⟨blk, hb, h⟩ := h
    obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hb
    rw [bind_eq_ok] at h; obtain ⟨ins, hi, h⟩ := h
    obtain ⟨hin, hsins⟩ := vidx_ok _ _ _ hi
    simp only [cast_usize] at hbl hin hsins
    cases ins <;> try solve | simp at h
    case MakeTuple dst elems stack =>
      cases stack
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_eq_ok] at h; obtain ⟨w, hw, h⟩ := h
        have hw' : w = next := congrArg Prod.snd (Result.ok_injective h)
        subst w
        obtain ⟨hp, hal⟩ := enqueue_tuple_children_sound f defs fx fi work elems next hw
        exact ⟨hp, elems.val, ⟨hv, b, i, hbl, hin, hs.symm, Or.inl ⟨dst, elems, hsins.symm, rfl⟩⟩, hal⟩
      · simp at h
    case MakeCons dst head tail =>
      rw [bind_eq_ok] at h; obtain ⟨w, hw, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨w', hw', h⟩ := h
      have hw'' : w' = next := congrArg Prod.snd (Result.ok_injective h)
      subst w'
      obtain ⟨hp, hhead⟩ := add_tree_child_sound _ _ _ _ _ _ _ hw
      obtain ⟨hp', htail⟩ := add_tree_child_sound _ _ _ _ _ _ _ hw'
      refine ⟨hp.trans hp', [head, tail],
        ⟨hv, b, i, hbl, hin, hs.symm, Or.inr ⟨dst, head, tail, hsins.symm, rfl⟩⟩, ?_⟩
      intro child hm
      simp at hm
      rcases hm with rfl | rfl
      · exact immediate_or_queued_prefix hp' hhead
      · exact htail

end BeamcProofs.Opt.Escape
