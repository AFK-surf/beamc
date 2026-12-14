import BeamcProofs.EncodeVerifyRows
import BeamcProofs.Top.NativeInstX86

/-!
`xretNotEntry` / `xretNe` (x86-64) from the validator: V1b's `entry_points` (#1438) gives the
`beamc_xret` symbol's offset `x ≠ 0`, no function's x-entry; `x86XRetAddr out` is that offset, a
`U32`, so it survives `BitVec.ofNat 64`.
-/

namespace BeamcProofs.Top.XRetFactsX86

open Aeneas Aeneas.Std Result
open BeamcCore.Verify BeamcProofs.Top

/-- `xretNotEntry` and `xretNe` from `verify_encoded_layout`. -/
theorem xret_facts {prog : BeamcCore.Mach.mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds steps rets}
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets))) (n : Nat) :
    x86FuncAt out n (BitVec.ofNat 64 (x86XRetAddr out)) = none ∧
      BitVec.ofNat 64 (x86XRetAddr out) ≠ 0 := by
  obtain ⟨⟨x, hx, hx0, hne⟩, -⟩ :=
    BeamcProofs.EncodeVerify.Rows.entry_points prog out w reds steps rets h
  have hxr : x86XRetAddr out = x := by
    have e : x86XRetAddr out = (BeamcProofs.EncodeVerify.Rows.xretOf out).getD 0 := rfl
    rw [e, hx]; rfl
  have hlt : x < 2 ^ 64 := by
    unfold BeamcProofs.EncodeVerify.Rows.xretOf at hx
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    have : s.offset.val < 2 ^ 32 := by scalar_tac
    omega
  have hval : (BitVec.ofNat 64 (x86XRetAddr out)).toNat = x := by
    rw [hxr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  refine ⟨?_, ?_⟩
  · unfold x86FuncAt
    rw [dif_neg]
    rintro ⟨g, -, hg⟩
    rw [hval] at hg
    unfold x86XEntryOf at hg
    cases hf : out.funcs.val[g]? with
    | none => rw [hf] at hg; exact hx0 hg.symm
    | some cf =>
      rw [hf] at hg
      exact hne cf (List.mem_of_getElem? hf) hg
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hval] at this
    exact hx0 this

end BeamcProofs.Top.XRetFactsX86
