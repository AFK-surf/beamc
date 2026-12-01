import BeamcProofs.Opt.EscapeClaims
import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def InBucket (idx : ClaimIndex) (f : Nat) (p c : Std.U32) : Prop :=
  ∃ bucket, idx.val[f]? = some bucket ∧ (p, c) ∈ bucket.val

/-- The index contains exactly the claims processed so far whose function has a bucket. -/
def IndexedClaimsPrefix (idx : ClaimIndex) (claims : Slice witness.NoEscapeParam) (j : Nat) : Prop :=
  ∀ f p c, InBucket idx f p c ↔ f < idx.val.length ∧ c.val < j ∧
    ∃ claim, claims.val[c.val]? = some claim ∧ claim.func.val = f ∧ claim.param = p

theorem empty_claim_index (nf : Std.Usize) (idx : ClaimIndex)
    (h : opt.escape.build_claim_index_loop0 nf (alloc.vec.Vec.new _) = ok idx) :
    idx.val.length = nf.val ∧ ∀ bucket ∈ idx.val, bucket.val = [] := by
  unfold opt.escape.build_claim_index_loop0 at h
  refine loop_success _ (fun v : ClaimIndex => v.val.length ≤ nf.val ∧ ∀ b ∈ v.val, b.val = [])
    (fun v : ClaimIndex => v.val.length = nf.val ∧ ∀ b ∈ v.val, b.val = [])
    ?_ ?_ _ _ (by simp) h
  · intro current next ⟨_, hempty⟩ hstep
    simp only [opt.escape.build_claim_index_loop0.body] at hstep
    split at hstep
    · rename_i hlt
      rw [bind_eq_ok] at hstep; obtain ⟨out, hout, hstep⟩ := hstep
      simp at hstep
      subst next
      have hout := push_ok _ _ _ hout
      have hb : current.val.length < nf.val := by simp at hlt; scalar_tac
      rw [hout]
      refine ⟨by simp; omega, fun b h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact hempty b h
      · simp at h; subst b; simp
    · simp at hstep
  · intro current out ⟨hlen, hempty⟩ hdone
    simp only [opt.escape.build_claim_index_loop0.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst out
      have hb : nf.val ≤ current.val.length := by simp at hge; scalar_tac
      exact ⟨by omega, hempty⟩

theorem index_prefix_zero (idx : ClaimIndex) (claims : Slice witness.NoEscapeParam)
    (h : ∀ b ∈ idx.val, b.val = []) : IndexedClaimsPrefix idx claims 0 := by
  intro f p c
  constructor
  · rintro ⟨bucket, hb, hm⟩
    have bin : bucket ∈ idx.val := List.mem_of_getElem? hb
    simp [h bucket bin] at hm
  · simp

theorem in_bucket_after_push (idx : ClaimIndex) (fi : Std.Usize)
    (slot next : alloc.vec.Vec (Std.U32 × Std.U32)) (k cid : Std.U32)
    (hfi : fi.val < idx.val.length) (hslot : slot = idx.val[fi.val])
    (hpush : alloc.vec.Vec.push slot (k, cid) = ok next) (f : Nat) (p c : Std.U32) :
    InBucket (idx.set fi next) f p c ↔ InBucket idx f p c ∨ (fi.val = f ∧ k = p ∧ cid = c) := by
  unfold InBucket
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
  by_cases he : fi.val = f
  · subst f
    simp only [if_pos, hfi, List.getElem?_eq_getElem hfi, Option.some.injEq]
    have hnext := push_ok _ _ _ hpush
    simp [hnext, hslot, List.mem_append, Prod.mk.injEq, eq_comm]
  · simp [he]

/-! The IDs in the worklist are `u32`, so the claim count must fit that index space. -/
theorem claim_index_matches (claims : Slice witness.NoEscapeParam) (nf : Std.Usize) (idx : ClaimIndex)
    (hfit : claims.val.length ≤ 2 ^ U32.numBits)
    (h : opt.escape.build_claim_index claims nf = ok idx) :
    idx.val.length = nf.val ∧ IndexedClaimsPrefix idx claims claims.val.length := by
  unfold opt.escape.build_claim_index at h
  rw [bind_eq_ok] at h; obtain ⟨empty, he, h⟩ := h
  obtain ⟨hlen, hempty⟩ := empty_claim_index _ _ he
  unfold opt.escape.build_claim_index_loop1 at h
  refine loop_success _ (fun (s : ClaimIndex × Std.Usize) => s.1.val.length = nf.val ∧
      s.2.val ≤ claims.val.length ∧ IndexedClaimsPrefix s.1 claims s.2.val)
    (fun v => v.val.length = nf.val ∧ IndexedClaimsPrefix v claims claims.val.length)
    ?_ ?_ _ _ ⟨hlen, by simp, by simpa using index_prefix_zero empty claims hempty⟩ h
  · rintro ⟨current, j⟩ state ⟨hlen, _, hinv⟩ hstep
    simp only at hlen hinv
    simp only [opt.escape.build_claim_index_loop1.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨claim, hclaim, hstep⟩ := hstep
      obtain ⟨hj, hr⟩ := sidx_ok _ _ _ hclaim
      have hget : claims.val[j.val]? = some claim := by simp [List.getElem?_eq_getElem hj, hr]
      simp only [lift, bind_ok] at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨current', hc, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨j', hj', hstep⟩ := hstep
      simp at hstep
      subst state
      have hnext := add1_ok _ _ hj'
      have hcast : (UScalar.cast .U32 j).val = j.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        rw [← U32.numBits]
        omega
      have heffect : current'.val.length = current.val.length ∧ ∀ f p c,
          InBucket current' f p c ↔ InBucket current f p c ∨
            (f < current.val.length ∧ c.val = j.val ∧ claim.func.val = f ∧ claim.param = p) := by
        split at hc
        · rw [bind_eq_ok] at hc; obtain ⟨⟨slot, back⟩, hs, hc⟩ := hc
          obtain ⟨hfi, hs', hback⟩ := vidx_mut_ok _ _ _ _ hs
          rw [hback] at hc
          change Std.bind (alloc.vec.Vec.push slot (claim.param, UScalar.cast .U32 j)) _ = _ at hc
          rw [bind_eq_ok] at hc; obtain ⟨new, hn, hc⟩ := hc
          have heq : current.set (UScalar.cast .Usize claim.func) new = current' := Result.ok_injective hc
          subst current'
          refine ⟨by simp, fun f p c => ?_⟩
          rw [in_bucket_after_push _ _ _ _ _ _ hfi hs' hn]
          simp only [cast_usize] at hfi ⊢
          constructor
          · rintro (hr | ⟨rfl, hparam, hcid⟩)
            · exact Or.inl hr
            · exact Or.inr ⟨hfi, hcid ▸ hcast, rfl, hparam⟩
          · rintro (hr | ⟨hf, hcid, hfn, hp⟩)
            · exact Or.inl hr
            · exact Or.inr ⟨hfn, hp, UScalar.eq_of_val_eq (hcast.trans hcid.symm)⟩
        · rename_i hge
          have heq : current = current' := Result.ok_injective hc
          subst current'
          have hno : nf.val ≤ claim.func.val := by simp at hge; scalar_tac
          refine ⟨rfl, fun f p c => ⟨Or.inl, ?_⟩⟩
          rintro (hr | ⟨hf, _, hfn, _⟩)
          · exact hr
          · omega
      refine ⟨heffect.1.trans hlen, by simp only [hnext]; omega, ?_⟩
      intro f p c
      simp only [hnext, heffect.1]
      rw [heffect.2 f p c, hinv f p c]
      constructor
      · rintro (⟨hf, hlt, hex⟩ | ⟨hf, hci, hfn, hp⟩)
        · exact ⟨hf, by omega, hex⟩
        · exact ⟨hf, by omega, claim, hci ▸ hget, hfn, hp⟩
      · rintro ⟨hf, hlt, cl, hc', hfn, hp⟩
        by_cases heq : c.val = j.val
        · rw [heq, hget] at hc'
          obtain rfl := Option.some.inj hc'
          exact Or.inr ⟨hf, heq, hfn, hp⟩
        · exact Or.inl ⟨hf, by omega, cl, hc', hfn, hp⟩
    · simp at hstep
  · rintro ⟨current, j⟩ out ⟨hlen, hbound, hinv⟩ hdone
    simp only at hlen hbound hinv
    simp only [opt.escape.build_claim_index_loop1.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst out
      have hlen' : claims.val.length ≤ j.val := by simp [Slice.len] at hge; scalar_tac
      exact ⟨hlen, by simpa only [Nat.le_antisymm hbound hlen'] using hinv⟩

end BeamcProofs.Opt.Escape
