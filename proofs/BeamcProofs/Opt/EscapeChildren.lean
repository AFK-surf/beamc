import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.EscapeImmediate

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

abbrev TreeWork := alloc.vec.Vec ssa.ValId

def ImmediateOrQueued (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (work : List ssa.ValId) (v : ssa.ValId) : Prop :=
  ImmediateEvidence f defs fx fi v ∨ v ∈ work

theorem immediate_or_queued_prefix {f defs fx fi work next v}
    (hp : work <+: next) (h : ImmediateOrQueued f defs fx fi work v) :
    ImmediateOrQueued f defs fx fi next v :=
  h.elim Or.inl (fun hm => Or.inr (hp.subset hm))

theorem add_tree_child_sound (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (child : ssa.ValId) (work next : TreeWork)
    (h : opt.escape.add_tree_child f defs fx fi child work = ok next) :
    work.val <+: next.val ∧ ImmediateOrQueued f defs fx fi next.val child := by
  unfold opt.escape.add_tree_child at h
  rw [bind_eq_ok] at h; obtain ⟨immediate, himm, h⟩ := h
  split at h
  · rename_i hy
    subst immediate
    have hw := Result.ok_injective h
    subst next
    exact ⟨⟨[], by simp⟩, Or.inl (is_immediate_sound _ _ _ _ _ himm)⟩
  · have hp := push_ok _ _ _ h
    rw [hp]
    exact ⟨List.prefix_append _ _, Or.inr (by simp)⟩

theorem enqueue_tuple_children_sound (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (fx : opt.facts.Facts) (fi : Std.Usize) (work elems next : TreeWork)
    (h : opt.escape.add_tree_children_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs fx fi work elems 0#usize = ok next) :
    work.val <+: next.val ∧ ∀ child ∈ elems.val, ImmediateOrQueued f defs fx fi next.val child := by
  unfold opt.escape.add_tree_children_loop at h
  refine loop_success _ (fun (s : TreeWork × Std.Usize) => work.val <+: s.1.val ∧
      PrefixAll elems.val s.2.val (fun _ => ImmediateOrQueued f defs fx fi s.1.val))
    (fun out => work.val <+: out.val ∧ ∀ child ∈ elems.val, ImmediateOrQueued f defs fx fi out.val child)
    ?_ ?_ _ _ (by simp [PrefixAll]) h
  · rintro ⟨w, i⟩ out ⟨hp, hinv⟩ hstep
    simp only at hp hinv
    simp only [opt.escape.add_tree_children_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨child, hc, hstep⟩ := hstep
      obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hc
      rw [bind_eq_ok] at hstep; obtain ⟨w', hw', hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨i', hi', hstep⟩ := hstep
      simp at hstep
      subst out
      have hi' := add1_ok _ _ hi'
      have ⟨hext, hchild⟩ := add_tree_child_sound f defs fx fi _ _ _ hw'
      refine ⟨hp.trans hext, ?_⟩
      simp only [hi']
      exact prefix_all_succ i.val hi _
        (fun j hj hj' => immediate_or_queued_prefix hext (hinv j hj hj')) hchild
    · simp at hstep
  · rintro ⟨w, i⟩ out ⟨hp, hinv⟩ hdone
    simp only at hp hinv
    simp only [opt.escape.add_tree_children_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst out
      refine ⟨hp, fun child hm => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hlen : elems.val.length ≤ i.val := by simp at hge; scalar_tac
      exact hinv j hj (by omega)

end BeamcProofs.Opt.Escape
