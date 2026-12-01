import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

abbrev ClaimIndex := alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32))

/-- The oracle named this function and argument, and the verifier's liveness bit is set. -/
def SupportedClaim (claims : Slice witness.NoEscapeParam) (live : Slice Bool)
    (callee param : Std.U32) : Prop :=
  ∃ (c : Nat) (hc : c < claims.val.length), live.val[c]? = some true ∧
    claims.val[c].func = callee ∧ claims.val[c].param = param

def BucketSupports (bucket : alloc.vec.Vec (Std.U32 × Std.U32)) (live : Slice Bool)
    (param : Std.U32) : Prop :=
  ∃ cid : Std.U32, (param, cid) ∈ bucket.val ∧ live.val[cid.val]? = some true

def SupportedIndexedClaim (idx : ClaimIndex) (live : Slice Bool) (callee param : Std.U32) : Prop :=
  ∃ hf : callee.val < idx.val.length, BucketSupports idx.val[callee.val] live param

theorem claim_holds_sound (claims : Slice witness.NoEscapeParam) (live : Slice Bool)
    (callee param : Std.U32) (h : opt.escape.claim_holds claims live callee param = ok true) :
    SupportedClaim claims live callee param := by
  unfold opt.escape.claim_holds opt.escape.claim_holds_loop at h
  refine loop_success _ (fun (s : Bool × Std.Usize) => s.1 = true → SupportedClaim claims live callee param)
    (fun b => b = true → SupportedClaim claims live callee param) ?_ ?_ _ true (by simp) h rfl
  · rintro ⟨found, c⟩ s' hf hstep
    simp only at hf
    simp only [opt.escape.claim_holds_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨active, ha, hstep⟩ := hstep
      obtain ⟨hc, rfl⟩ := sidx_ok _ _ _ ha
      rw [bind_eq_ok] at hstep; obtain ⟨found', hfound', hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨next, _, hstep⟩ := hstep
      simp at hstep
      subst s'
      intro htrue
      simp only at htrue
      subst found'
      split at hfound'
      · rename_i hactive
        rw [bind_eq_ok] at hfound'; obtain ⟨claim, hclaim, hfound'⟩ := hfound'
        obtain ⟨hcl, rfl⟩ := sidx_ok _ _ _ hclaim
        split at hfound'
        · rename_i hfunc
          split at hfound'
          · rename_i hparam
            exact ⟨c.val, hcl, by simp [List.getElem?_eq_getElem hc, hactive], hfunc, hparam⟩
          · exact hf (by simpa using hfound')
        · exact hf (by simpa using hfound')
      · exact hf (by simpa using hfound')
    · simp at hstep
  · rintro ⟨found, c⟩ b hf hdone
    simp only [opt.escape.claim_holds_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · simp at hdone
      subst b
      exact hf

theorem claim_holds_idx_sound (idx : ClaimIndex) (live : Slice Bool) (callee param : Std.U32)
    (h : opt.escape.claim_holds_idx idx live callee param = ok true) :
    SupportedIndexedClaim idx live callee param := by
  unfold opt.escape.claim_holds_idx at h
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  · rw [bind_eq_ok] at h; obtain ⟨bucket, hb, h⟩ := h
    obtain ⟨hfi, hbucket⟩ := vidx_ok _ _ _ hb
    simp only [cast_usize] at hfi hbucket
    refine ⟨hfi, ?_⟩
    rw [← hbucket]
    unfold opt.escape.claim_holds_idx_loop at h
    refine loop_success _ (fun (s : Std.Usize × Bool) => s.2 = true → BucketSupports bucket live param)
      (fun b => b = true → BucketSupports bucket live param) ?_ ?_ _ true (by simp) h rfl
    · rintro ⟨j, found⟩ s' hf hstep
      simp only at hf
      simp only [opt.escape.claim_holds_idx_loop.body] at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨⟨p, cid⟩, hv, hstep⟩ := hstep
        obtain ⟨hj, hentry⟩ := vidx_ok _ _ _ hv
        change Std.bind _ (fun found' => Std.bind (j + 1#usize)
          (fun next => ok (cont (next, found')))) = ok (cont s') at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨found', hfound', hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨next, _, hstep⟩ := hstep
        simp at hstep
        subst s'
        intro htrue
        simp only at htrue
        subst found'
        split at hfound'
        · rename_i hparam
          subst p
          simp only [lift, bind_ok] at hfound'
          rw [bind_eq_ok] at hfound'; obtain ⟨active, ha, hfound'⟩ := hfound'
          obtain ⟨hc, hactive⟩ := sidx_ok _ _ _ ha
          simp only [cast_usize] at hc hactive
          split at hfound'
          · rename_i hyes
            exact ⟨cid, by rw [hentry]; exact List.getElem_mem hj,
              by simp [List.getElem?_eq_getElem hc, ← hactive, hyes]⟩
          · exact hf (by simpa using hfound')
        · exact hf (by simpa using hfound')
      · simp at hstep
    · rintro ⟨j, found⟩ b hf hdone
      simp only [opt.escape.claim_holds_idx_loop.body] at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · simp at hdone
        subst b
        exact hf

end BeamcProofs.Opt.Escape
