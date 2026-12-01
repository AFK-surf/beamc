import BeamcProofs.Opt.EscapeReadOnly

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def ClaimChecked (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (idx : ClaimIndex) (live : Slice Bool) (i : Nat) : Prop :=
  ∃ claim, claims.val[i]? = some claim ∧
    ∃ (hf : claim.func.val < p.functions.val.length)
      (he : 0 < p.functions.val[claim.func.val].blocks.val.length)
      (hp : claim.param.val < p.functions.val[claim.func.val].blocks.val[0].params.val.length),
    opt.escape.read_only_uses_idx p.functions.val[claim.func.val]
      p.functions.val[claim.func.val].blocks.val[0].params.val[claim.param.val] idx live = ok true

theorem stable_claim_checked (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (idx : ClaimIndex) (live out : Slice Bool) (i : Std.Usize)
    (h : opt.escape.prune_live_claim p claims idx live i = ok (false, out)) :
    out = live ∧ (live.val[i.val]? = some true → ClaimChecked p claims idx live i.val) := by
  unfold opt.escape.prune_live_claim at h
  rw [bind_eq_ok] at h; obtain ⟨active, ha, h⟩ := h
  obtain ⟨hi, ha⟩ := sidx_ok _ _ _ ha
  split at h
  · rw [bind_eq_ok] at h; obtain ⟨claim, hc, h⟩ := h
    obtain ⟨hc, heq⟩ := sidx_ok _ _ _ hc
    simp only [lift, bind_ok] at h
    change (if UScalar.cast .Usize claim.func < alloc.vec.Vec.len p.functions then _ else _) = _ at h
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨f, hlookup, h⟩ := h
      obtain ⟨hfunc, heqf⟩ := vidx_ok _ _ _ hlookup
      simp only [cast_usize] at hfunc heqf
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h
      split at h
      · simp [bind_eq_ok] at h
      · rw [bind_eq_ok] at h; obtain ⟨entry, hentry, h⟩ := h
        obtain ⟨he, heqe⟩ := vidx_ok _ _ _ hentry
        change 0 < f.blocks.val.length at he
        change entry = f.blocks.val[0] at heqe
        change (if UScalar.cast .Usize claim.param < alloc.vec.Vec.len entry.params then _ else _) = _ at h
        split at h
        · rw [bind_eq_ok] at h; obtain ⟨v, hv, h⟩ := h
          obtain ⟨hp, hv⟩ := vidx_ok _ _ _ hv
          simp only [cast_usize] at hp hv
          rw [bind_eq_ok] at h; obtain ⟨good, hg, h⟩ := h
          split at h
          · rename_i ht
            have hout : live = out := congrArg Prod.snd (Result.ok_injective h)
            subst f entry v good
            exact ⟨hout.symm, fun _ => ⟨claim, (List.getElem?_eq_getElem hc).trans (congrArg some heq.symm),
              hfunc, he, hp, hg⟩⟩
          · simp [bind_eq_ok] at h
        · simp [bind_eq_ok] at h
    · simp [bind_eq_ok] at h
  · rename_i hfalse
    refine ⟨(congrArg Prod.snd (Result.ok_injective h)).symm, fun hbit => ?_⟩
    exact (hfalse (by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq, ← ha] using hbit)).elim

end BeamcProofs.Opt.Escape
