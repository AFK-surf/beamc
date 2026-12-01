import BeamcProofs.Opt.EscapeFresh
import BeamcProofs.Opt.EscapeCountBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def UniqueNode (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (work : List ssa.ValId) (v : ssa.ValId) : Prop :=
  countInFunction f v = 1 ∧ ∃ children, HeapChildren f defs v children ∧
    ∀ child ∈ children, ImmediateOrQueued f defs fx fi work child

theorem unique_node_prefix {f defs fx fi work next v}
    (hp : work <+: next) (h : UniqueNode f defs fx fi work v) : UniqueNode f defs fx fi next v := by
  obtain ⟨hc, children, hf, hall⟩ := h
  exact ⟨hc, children, hf, fun child hm => immediate_or_queued_prefix hp (hall child hm)⟩

def CheckedTreePrefix (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (msg : ssa.ValId) (work : TreeWork) (cur : Std.Usize) : Prop :=
  msg ∈ work.val ∧ cur.val ≤ work.val.length ∧
    PrefixAll work.val cur.val (fun _ => UniqueNode f defs fx fi work.val)

private theorem advance_prefix {f defs fx fi msg work next} {cur cur' : Std.Usize}
    (h : CheckedTreePrefix f defs fx fi msg work cur) (he : cur'.val = cur.val + 1)
    (hp : work.val <+: next.val) (hc : cur.val < work.val.length)
    (hn : UniqueNode f defs fx fi next.val work.val[cur.val]) :
    CheckedTreePrefix f defs fx fi msg next cur' := by
  have hlength := hp.length_le
  refine ⟨hp.subset h.1, by omega, fun i hi hilt => ?_⟩
  by_cases heq : i = cur.val
  · subst i
    simpa only [← hp.getElem hc] using hn
  · have hi' : i < cur.val := by omega
    have hwork : i < work.val.length := by omega
    have hchecked := unique_node_prefix hp (h.2.2 i hwork hi')
    simpa only [← hp.getElem hwork] using hchecked

theorem unique_loop_sound (f f' : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (fx : opt.facts.Facts) (fi : Std.Usize) (msg : ssa.ValId) (work next : TreeWork)
    (cur : Std.Usize) (accepted : Bool) (hw : msg ∈ work.val)
    (h : opt.escape.unique_tree_loop f defs fx fi work 0#usize true = ok (f', next, cur, accepted)) :
    f' = f ∧ (accepted = true → CheckedTreePrefix f defs fx fi msg next cur) := by
  unfold opt.escape.unique_tree_loop at h
  refine loop_success _ (fun (s : TreeWork × Std.Usize × Bool) =>
      s.2.2 = true → CheckedTreePrefix f defs fx fi msg s.1 s.2.1)
    (fun (s : ssa.SsaFunction × TreeWork × Std.Usize × Bool) => s.1 = f ∧
      (s.2.2.2 = true → CheckedTreePrefix f defs fx fi msg s.2.1 s.2.2.1))
    ?_ ?_ _ _ (by simp [CheckedTreePrefix, PrefixAll, hw]) h
  · rintro ⟨buffer, i, flag⟩ state hinv hstep
    simp only at hinv
    simp only [opt.escape.unique_tree_loop.body] at hstep
    split at hstep
    · rename_i hflag
      split at hstep
      · split at hstep
        · rw [bind_eq_ok] at hstep; obtain ⟨v, hv, hstep⟩ := hstep
          obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hv
          rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
          rw [bind_eq_ok] at hstep; obtain ⟨n, hn, hstep⟩ := hstep
          split at hstep
          · simp at hstep
            subst state
            simp
          · rename_i hcount
            have hc : countInFunction f buffer.val[i.val] = 1 := by
              have hvn : n.val = 1 := by simpa using hcount
              exact (use_count_sound _ _ _ hn).symm.trans hvn
            rw [bind_eq_ok] at hstep; obtain ⟨⟨good, out⟩, ht, hstep⟩ := hstep
            change ok (cont (out, j, good)) = ok (cont state) at hstep
            simp at hstep
            subst state
            intro hgood
            simp only at hgood
            subst good
            have ⟨hp, hmore⟩ := add_tree_children_sound _ _ _ _ _ _ _ ht
            exact advance_prefix (hinv hflag) (add1_ok _ _ hj) hp hi ⟨hc, hmore⟩
        · simp at hstep
      · simp at hstep
    · simp at hstep
  · rintro ⟨buffer, i, flag⟩ output hinv hdone
    simp only [opt.escape.unique_tree_loop.body] at hdone
    split at hdone
    · split at hdone
      · split at hdone
        · rw [bind_eq_ok] at hdone; obtain ⟨_, _, hdone⟩ := hdone
          rw [bind_eq_ok] at hdone; obtain ⟨_, _, hdone⟩ := hdone
          rw [bind_eq_ok] at hdone; obtain ⟨_, _, hdone⟩ := hdone
          split at hdone
          · simp at hdone
          · simp [bind_eq_ok] at hdone
        · simp at hdone; subst output; exact ⟨rfl, hinv⟩
      · simp at hdone; subst output; exact ⟨rfl, hinv⟩
    · simp at hdone; subst output; exact ⟨rfl, hinv⟩

end BeamcProofs.Opt.Escape
