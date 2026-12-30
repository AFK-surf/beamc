import BeamcProofs.CertCheck.RegFile

/-!
# `certcheck_mach::leaf` is `decodeLeaf` (rule 5)

The extracted leaf decoder and the word arena's (`MachInv.decodeLeaf`) agree: a node is a read
leaf for the checker exactly when `wArena` decodes it as `InReg` / `InFlags` / `InMem`, with the
same register, address and width.
-/

namespace BeamcProofs.CertCheck.LeafDecode

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- An extracted leaf as a word-arena node. -/
def leafW : certcheck_mach.Leaf → WNode
  | .Reg r => .InReg ⟨BitVec.ofNat 32 r.val⟩
  | .Flags => .InFlags
  | .Mem a w => .InMem a ⟨BitVec.ofNat 8 w.val⟩

theorem consts :
    certcheck_mach.OPQ_IN_FLAGS = 61863#u32 ∧ certcheck_mach.OPQ_IN_REG = 509607936#u32 ∧
    certcheck_mach.OPQ_IN_MEM = 506462208#u32 ∧ certcheck_mach.IN_REG_LIMIT = 65536#u32 ∧
    ssa_sym.sym.NONE = 4294967295#u32 := by
  refine ⟨by unfold certcheck_mach.OPQ_IN_FLAGS; rfl, by unfold certcheck_mach.OPQ_IN_REG; rfl,
    by unfold certcheck_mach.OPQ_IN_MEM; rfl, by unfold certcheck_mach.IN_REG_LIMIT; rfl, ?_⟩
  unfold ssa_sym.sym.NONE
  first | rfl | (unfold core.num.U32.MAX; rfl) | decide

theorem sub32_val {a b c : Std.U32} (h : a - b = ok c) : c.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this
  simp at this
  omega

theorem cast8_val {a : Std.U32} {c : Std.U8} (h : lift (UScalar.cast .U8 a) = ok c)
    (hlt : a.val < 256) : c.val = a.val := by
  have e := Result.ok_injective h
  rw [← e]
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
/-- **The decoders agree** (from `= ok`). -/
theorem leaf_decode {n : BeamcCore.Opt.ssa_sym.sym.Node} {l : Option certcheck_mach.Leaf}
    (h : certcheck_mach.leaf n = ok l) : decodeLeaf n = l.map leafW := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts
  cases n <;> unfold certcheck_mach.leaf at h <;> (try simp only at h) <;> try (okc h; rfl)
  rename_i k a b
  rw [c1, c2, c3, c4, c5] at h
  simp only [decodeLeaf]
  -- unfold every branch of the extracted decision tree, then compare value facts
  repeat' (first
    | (split at h)
    | (rw [bind_eq_ok] at h
       obtain ⟨i, hi, h⟩ := h
       first
         | (have := sub32_val hi)
         | (have := cast8_val hi (by scalar_tac))
         | skip))
  all_goals (try (have h' := Result.ok_injective h; subst h'))
  all_goals (try subst h)
  all_goals (try (cases h))
  all_goals (try (symm at h; subst h))
  all_goals (simp only [Option.map, leafW])
  all_goals (split_ifs <;> first
    | (with_reducible rfl)
    | (cases h; with_reducible rfl)
    | (exfalso; scalar_tac)
    | (cases h; exfalso; scalar_tac)
    | (cases h
       exact congrArg (fun n => some (WNode.InReg ⟨BitVec.ofNat 32 n⟩)) (by scalar_tac))
    | (cases h
       exact congrArg (fun n => some (WNode.InMem _ ⟨BitVec.ofNat 8 n⟩)) (by scalar_tac))
    | (exact congrArg (fun n => some (WNode.InReg ⟨BitVec.ofNat 32 n⟩)) (by scalar_tac))
    | (exact congrArg (fun n => some (WNode.InMem _ ⟨BitVec.ofNat 8 n⟩)) (by scalar_tac)))

end BeamcProofs.CertCheck.LeafDecode
