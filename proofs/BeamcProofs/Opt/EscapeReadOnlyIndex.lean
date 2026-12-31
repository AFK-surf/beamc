import BeamcProofs.Opt.EscapeClaimIndex
import BeamcProofs.Opt.EscapeReadOnly

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

theorem indexed_claim_of_vec (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex)
    (live : Slice Bool) (hidx : IndexedClaimsPrefix idx claims claims.val.length)
    (callee param : Std.U32) (h : SupportedIndexedClaim idx live callee param) :
    SupportedClaim claims live callee param := by
  obtain ⟨hf, c, hb, hbit⟩ := h
  have hin : InBucket idx callee.val param c :=
    ⟨idx.val[callee.val], List.getElem?_eq_getElem hf, hb⟩
  obtain ⟨_, hc, row, hget, hfunc, hp⟩ := (hidx callee.val param c).1 hin
  have hrow : claims.val[c.val] = row := by
    simpa only [List.getElem?_eq_getElem hc, Option.some.injEq] using hget
  exact ⟨c.val, hc, hbit, hrow ▸ UScalar.eq_of_val_eq hfunc, hrow ▸ hp⟩

/-- An exact index can be forgotten: every allowed call refers to an actual surviving claim. -/
theorem read_only_of_index (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex)
    (live : Slice Bool) (hidx : IndexedClaimsPrefix idx claims claims.val.length)
    (v : ssa.ValId) (f : ssa.SsaFunction)
    (h : ReadOnlyFunction (Array.to_slice (Std.Array.empty witness.NoEscapeParam)) idx true live v f) :
    ReadOnlyFunction claims (alloc.vec.Vec.new _) false live v f := by
  intro blk hb
  obtain ⟨hterm, hins⟩ := h blk hb
  refine ⟨hterm, ?_⟩
  intro ins hi
  have hs := hins ins hi
  cases ins <;> try exact hs
  case CallDirect _ callee args _ =>
    intro j hj huse
    exact indexed_claim_of_vec claims idx live hidx callee (UScalar.cast .U32 j) (hs j hj huse)

end BeamcProofs.Opt.Escape
