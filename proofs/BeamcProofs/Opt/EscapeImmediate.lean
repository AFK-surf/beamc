import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def ImmediateFact (fact : witness.ValFact) : Prop :=
  match fact with
  | .SmallInt .. | .Atom .. | .Boolean | .Nil => True
  | _ => False

def ImmediateConstant (ins : ssa.SsaInstr) : Prop :=
  match ins with
  | .ConstSmall .. | .ConstAtom .. | .ConstNil .. => True
  | _ => False

def ImmediateEvidence (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (v : ssa.ValId) : Prop :=
  (∃ fact, opt.facts.Facts.val fx fi v = ok fact ∧ ImmediateFact fact) ∨
  ∃ (hv : v.val < defs.val.length) (b i : Std.U32)
    (hb : b.val < f.blocks.val.length) (hi : i.val < f.blocks.val[b.val].instrs.val.length),
    defs.val[v.val] = .Instr b i ∧ ImmediateConstant f.blocks.val[b.val].instrs.val[i.val]

theorem is_immediate_sound (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (fx : opt.facts.Facts) (fi : Std.Usize) (v : ssa.ValId)
    (h : opt.escape.is_immediate f defs fx fi v = ok true) : ImmediateEvidence f defs fx fi v := by
  unfold opt.escape.is_immediate at h
  rw [bind_eq_ok] at h; obtain ⟨fact, hf, h⟩ := h
  cases fact
  all_goals first
  | exact Or.inl ⟨_, hf, by trivial⟩
  | right
    simp only [lift, bind_ok] at h
    change Std.bind (Slice.index_usize defs (UScalar.cast .Usize v)) _ = _ at h
    rw [bind_eq_ok] at h; obtain ⟨site, hs, h⟩ := h
    obtain ⟨hv, hs⟩ := sidx_ok _ _ _ hs
    simp only [cast_usize] at hv hs
    cases site <;> try solve | change ok false = ok true at h; simp at h
    case Instr =>
      rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
      obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hblk
      rw [bind_eq_ok] at h; obtain ⟨ins, hins, h⟩ := h
      obtain ⟨hi, he⟩ := vidx_ok _ _ _ hins
      simp only [cast_usize] at hb hi he
      refine ⟨hv, _, _, hb, hi, hs.symm, ?_⟩
      rw [← he]
      cases ins <;> first | trivial | change ok false = ok true at h; simp at h

end BeamcProofs.Opt.Escape
