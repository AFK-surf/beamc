import BeamcProofs.Ssa.VerifyDomSlots
import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

abbrev DefOrigin := Nat → Std.U32 → Std.I64 → Prop

def DefTableSound (d : ssa.verify.Defs) (origin : DefOrigin) : Prop :=
  d.node.val.length = d.pos.val.length ∧
  ∀ v node pos, d.node.val[v]? = some node → d.pos.val[v]? = some pos →
    node ≠ ssa.verify.NONE → origin v node pos

theorem set_def_sound (before after : ssa.verify.Defs) (origin : DefOrigin)
    (v : ssa.ValId) (node : Std.U32) (pos : Std.I64)
    (ht : DefTableSound before origin) (ho : origin v.val node pos)
    (h : ssa.verify.set_def before v node pos = ok (true, after)) :
    DefTableSound after origin := by
  unfold ssa.verify.set_def at h
  simp only [lift, bind_ok] at h
  change (if UScalar.cast .Usize v >= alloc.vec.Vec.len before.node then _ else _) = _ at h
  split at h
  · simp at h
  · rw [bind_eq_ok] at h; obtain ⟨old, _, h⟩ := h
    split at h
    · simp at h
    · rw [bind_eq_ok] at h; obtain ⟨⟨oldNode, nodeBack⟩, hn, h⟩ := h
      change Std.bind (alloc.vec.Vec.index_mut _ before.pos _) _ = _ at h
      rw [bind_eq_ok] at h; obtain ⟨⟨oldPos, posBack⟩, hp, h⟩ := h
      obtain ⟨hni, _, rfl⟩ := vidx_mut_ok _ _ _ _ hn
      obtain ⟨hpi, _, rfl⟩ := vidx_mut_ok _ _ _ _ hp
      have he := congrArg Prod.snd (Result.ok_injective h)
      simp only at he
      subst after
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using ht.1, ?_⟩
      intro j onode opos hj hk hmark
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set] at hj hk
      by_cases heq : v.val = j
      · subst j
        simp only [cast_usize] at hni hpi hj hk
        simp [hni] at hj
        simp [hpi] at hk
        exact hj ▸ hk ▸ ho
      · simp only [cast_usize, heq, ↓reduceIte] at hj hk
        exact ht.2 j onode opos hj hk hmark

theorem set_defs_sound (before after : ssa.verify.Defs) (origin : DefOrigin)
    (values : Slice ssa.ValId) (node : Std.U32) (pos : Std.I64)
    (ht : DefTableSound before origin) (horigin : ∀ v ∈ values.val, origin v.val node pos)
    (h : ssa.verify.set_defs before values node pos = ok (true, after)) :
    DefTableSound after origin := by
  unfold ssa.verify.set_defs ssa.verify.set_defs_loop at h
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true → DefTableSound s.1 origin)
    (fun (s : Bool × ssa.verify.Defs) => s.1 = true → DefTableSound s.2 origin)
    ?_ ?_ _ _ (fun _ => ht) h rfl
  · rintro ⟨current, flag, k⟩ next hinv hstep
    simp only [ssa.verify.set_defs_loop.body] at hstep
    change (if k < Slice.len values then _ else _) = _ at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, b⟩, hset, hstep⟩ := hstep
      change Std.bind (k + 1#usize) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨k', _, hstep⟩ := hstep
      simp at hstep
      subst next
      intro htrue
      change b = true at htrue
      subst b
      split at hset
      · rename_i hflag
        rw [bind_eq_ok] at hset; obtain ⟨value, hv, hset⟩ := hset
        obtain ⟨hv, he⟩ := sidx_ok _ _ _ hv
        rw [bind_eq_ok] at hset; obtain ⟨⟨ok', output⟩, hout, hset⟩ := hset
        change ok (output, ok') = ok (after, true) at hset
        simp at hset
        obtain ⟨rfl, rfl⟩ := hset
        exact set_def_sound _ _ _ _ _ _ (hinv hflag)
          (horigin value (he.symm ▸ List.getElem_mem hv)) hout
      · simp_all
    · simp at hstep
  · rintro ⟨current, flag, k⟩ out hinv hdone
    simp only [ssa.verify.set_defs_loop.body] at hdone
    change (if k < Slice.len values then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · simp at hdone
      subst out
      exact hinv

end BeamcProofs.Ssa
