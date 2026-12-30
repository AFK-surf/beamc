import BeamcProofs.DiffFuzz.A64Step

/-!
# AArch64 words that fall through

`A64Falls w`: `w` decodes, every execution of it moves the pc by 4, and it is not the NaN case
(so it is deterministic, `a64_exec_det`). The frame words (`str`/`ldr`/`stp`/`ldp` on `SP`, and the
`SP` adjustment `add`/`sub sp, sp, #imm`) fall through; `A64RunIn.lean` upgrades a `Star` run of
such words to a `RunWithin` run.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs BeamcProofs.A64

/-- Word `w` falls through: it decodes, every execution of it moves the pc by 4, and it is not
the NaN case. -/
def A64Falls (w : BitVec 32) : Prop :=
  ∃ i, decodeA64 w = some i ∧ (∀ t t', ExecA64 t i t' → t'.pc = t.pc + 4) ∧ ∀ t, ¬ A64NanSelf t i

theorem A64St.wz_pc (s : A64St) (r : Reg) (v : BitVec 64) : (s.wz r v).pc = s.pc := by
  unfold A64St.wz; split <;> rfl

theorem A64St.wsp_pc (s : A64St) (r : Reg) (v : BitVec 64) : (s.wsp r v).pc = s.pc := by
  unfold A64St.wsp; split <;> rfl

theorem a64Falls_ldStImm {w : BitVec 32} {load : Bool} {rt rn : Reg} {off : BitVec 12}
    (hd : decodeA64 w = some (.ldStImm load false rt rn off)) : A64Falls w := by
  refine ⟨_, hd, fun t t' h => ?_, fun t ⟨_, _, h, _⟩ => by cases h⟩
  cases h
  cases load <;> simp only [A64St.transfer64, A64St.wz, A64St.adv, Bool.false_eq_true, ite_true,
    ite_false] <;> (try split) <;> rfl

theorem a64Falls_pair {w : BitVec 32} {load : Bool} {rt1 rt2 rn : Reg} {imm7 : BitVec 7}
    (hd : decodeA64 w = some (.pair load 2 rt1 rt2 rn imm7)) : A64Falls w := by
  refine ⟨_, hd, fun t t' h => ?_, fun t ⟨_, _, h, _⟩ => by cases h⟩
  cases h
  simp only [A64St.pairExec, A64St.adv]
  rw [if_pos trivial]
  split <;> simp [A64St.wz_pc]

theorem a64Falls_addSubImm {w : BitVec 32} {sub lsl : Bool} {rd rn : Reg} {imm12 : BitVec 12}
    (hd : decodeA64 w = some (.addSubImm sub false lsl rd rn imm12)) : A64Falls w := by
  refine ⟨_, hd, fun t t' h => ?_, fun t ⟨_, _, h, _⟩ => by cases h⟩
  cases h
  simp only [A64St.adv, Bool.false_eq_true, ite_false, A64St.wsp_pc]

theorem a64Falls_cons {w : BitVec 32} {ws : List (BitVec 32)} (h : A64Falls w)
    (hs : ∀ v ∈ ws, A64Falls v) : ∀ v ∈ w :: ws, A64Falls v := by
  intro v hv; rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem a64Falls_append {ws1 ws2 : List (BitVec 32)} (h1 : ∀ v ∈ ws1, A64Falls v)
    (h2 : ∀ v ∈ ws2, A64Falls v) : ∀ v ∈ ws1 ++ ws2, A64Falls v := by
  intro v hv; rcases List.mem_append.mp hv with hv | hv
  · exact h1 v hv
  · exact h2 v hv

end BeamcProofs.Sim
