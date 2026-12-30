import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def PrefixAny {α : Type} (xs : List α) (n : Nat) (p : Nat → α → Prop) : Prop :=
  ∃ (j : Nat) (hj : j < xs.length), j < n ∧ p j xs[j]

theorem prefix_any_succ {α : Type} {xs : List α} (n : Nat) (hn : n < xs.length)
    (p : Nat → α → Prop) : PrefixAny xs (n + 1) p ↔ PrefixAny xs n p ∨ p n xs[n] := by
  constructor
  · rintro ⟨j, hj, hjn, hp⟩
    by_cases he : j = n
    · subst j; exact Or.inr hp
    · exact Or.inl ⟨j, hj, by omega, hp⟩
  · rintro (⟨j, hj, hjn, hp⟩ | hp)
    · exact ⟨j, hj, by omega, hp⟩
    · exact ⟨n, hn, by omega, hp⟩

def PrefixAll {α : Type} (xs : List α) (n : Nat) (p : Nat → α → Prop) : Prop :=
  ∀ j (hj : j < xs.length), j < n → p j xs[j]

theorem prefix_all_succ {α : Type} {xs : List α} (n : Nat) (hn : n < xs.length)
    (p : Nat → α → Prop) : PrefixAll xs n p → p n xs[n] → PrefixAll xs (n + 1) p := by
  intro hp hall j hj hlt
  by_cases he : j = n
  · subst j; exact hall
  · exact hp j hj (by omega)

theorem has_spec (xs : Slice ssa.ValId) (v : ssa.ValId) (result : Bool)
    (h : opt.escape.has xs v = ok result) : result = true ↔ v ∈ xs.val := by
  unfold opt.escape.has opt.escape.has_loop at h
  refine loop_success _ (fun (s : Std.Usize × Bool) =>
      s.2 = true ↔ PrefixAny xs.val s.1.val (fun _ x => x = v))
    (fun b => b = true ↔ v ∈ xs.val) ?_ ?_ _ result (by simp [PrefixAny]) h
  · rintro ⟨k, seen⟩ k' hseen hstep
    simp only at hseen
    simp only [opt.escape.has_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨x, hx, hstep⟩ := hstep
      obtain ⟨hk, rfl⟩ := sidx_ok _ _ _ hx
      simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨seen', hflag, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨next, hnext, hstep⟩ := hstep
      simp at hstep
      subst k'
      have hnext := add1_ok _ _ hnext
      simp only [hnext, prefix_any_succ k.val hk]
      by_cases he : xs.val[k.val] = v
      · simp [he] at hflag ⊢
        exact hflag
      · simp [he] at hflag ⊢
        rwa [← hflag]
    · simp at hstep
  · rintro ⟨k, seen⟩ b hseen hdone
    simp only at hseen
    simp only [opt.escape.has_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst b
      rw [hseen]
      have hlen : xs.val.length ≤ k.val := by simp [Slice.len] at hge; scalar_tac
      constructor
      · rintro ⟨j, hj, -, rfl⟩
        exact List.getElem_mem hj
      · intro hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact ⟨j, hj, by omega, rfl⟩

theorem has_false (xs : Slice ssa.ValId) (v : ssa.ValId)
    (h : opt.escape.has xs v = ok false) : v ∉ xs.val :=
  fun hv => Bool.noConfusion ((has_spec xs v false h).2 hv)

theorem uses_buffer_empty (uses out : alloc.vec.Vec ssa.ValId)
    (h : alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone uses 0#usize 0#u32 = ok out) :
    out = alloc.vec.Vec.new ssa.ValId := by
  have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone uses 0#usize 0#u32 rfl
  rw [h] at spec
  have hv : out.val = [] := by simpa [List.resize] using ((WP.spec_ok out).mp spec)
  rw [alloc.vec.Vec.eq_iff]
  exact hv

theorem vidx_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (item : α)
    (back : α → alloc.vec.Vec α)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (item, back)) :
    ∃ hi : i.val < v.val.length, item = v.val[i.val] ∧ back = v.set i := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  change Std.bind (alloc.vec.Vec.index_usize v i) _ = ok (item, back) at h
  rw [bind_eq_ok] at h; obtain ⟨x, hx, h⟩ := h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rwa [alloc.vec.Vec.index_slice_index]
  obtain ⟨hi, hx⟩ := vidx_ok _ _ _ hx'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨hi, hx, rfl⟩

end BeamcProofs.Opt.Escape
