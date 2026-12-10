import BeamcProofs.Sim.MachToIsa.X86Block

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86

theorem x86_shift_block {bs op d amt} (hd : d.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0xC1], (shiftDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)),
        [(amt &&& 63#u8).bv]⟩) : BlockX86 bs (effOp (.Shift op d amt)) := by
  intro code s m hf h _
  have hm : (amt &&& 63#u8).bv.toNat = amt.val % 64 := by
    change (amt &&& 63#u8).val = _
    rw [UScalar.val_and, show (63#u8 : Std.U8).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hn : (amt &&& 63#u8).bv.toNat % 64 = amt.val % 64 := by rw [hm, Nat.mod_mod]
  have hp : (s.shift op (d.bv.setWidth 4) (amt &&& 63#u8).bv).pc = s.pc := by
    simp only [X86St.shift]
    split <;> rfl
  refine ⟨_, x86_run_one hf dec ExecX86.shift, congrArg (· + bs.length) hp, ?_⟩
  simp only [effOp, X86St.shift, hn, x86_reg4 d hd, h.regs _ hd]
  by_cases hzero : amt.val % 64 = 0
  · have heq : shiftVal op (m.regs d.val) 0 = m.regs d.val := by
      cases op <;> simp [shiftVal]
    simp only [hzero, ite_true, MState.shift, ne_eq, not_true_eq_false, and_false, ite_false]
    rw [heq]
    refine ⟨?_, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩
    intro r hr
    simpa [X86St.adv, MState.set, MState.setFlags, Function.update] using h.tracked r hr
  · simp only [hzero, ite_false, MState.shift, ne_eq, not_false_eq_true, and_true]
    split
    · refine ⟨x86_write_regs h d _ hd, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], ?_⟩
      intro src hsrc
      simp only [MState.setFlags, Option.some.injEq] at hsrc
      subst hsrc
      simp [X86FlagSrcAgree, X86St.adv]
    · exact ⟨x86_write_regs h d _ hd, by simp [MState.setFlags], h.mem, by simp [MState.setFlags],
        by simp [MState.setFlags]⟩

end BeamcProofs.Sim
