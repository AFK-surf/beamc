import BeamcProofs.Sim.MachToIsa.X86Program
import BeamcProofs.Sim.MachToIsa.A64Program
import BeamcProofs.Sim.MachToIsa.X86Reds
import BeamcProofs.Sim.MachToIsa.A64Reds

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core
open BeamcProofs.X86 (decodeX86)

def machDebit (reg : U8) (cost : I32) (m : MState) : MState :=
  (effOp (.AluRI .Sub reg cost) m).adv

/-- A `RedsCheck` in the local Mach fragment consists of the pinned debit
and its immediately following conditional branch. -/
structure MachReduction (ops : List mach.MachOp) (reg : U8) (cost : I32)
    (m : MState) (taken : Bool) (next : MState) : Prop where
  positive : 0 < cost.val
  width : cost.val < 4096
  debit : ops[m.pc]? = some (.AluRI .Sub reg cost)
  branch : ∃ label, ops[m.pc + 1]? = some (.Jcc .Le label) ∧
    if taken then ∃ k, LabelAt ops label k ∧ next = (machDebit reg cost m).goto k
    else next = (machDebit reg cost m).adv
  condition : (machDebit reg cost m).condition .Le = some taken

private theorem cost_toNat (cost : I32) (positive : 0 ≤ cost.val) : cost.bv.toNat = cost.val.toNat := by
  have signed : cost.bv.toInt = cost.val := rfl
  have comparison := BitVec.toInt_eq_toNat_cond cost.bv
  have bounded := cost.bv.isLt
  rw [signed] at comparison
  split at comparison <;> omega

private theorem cost_word (cost : I32) (nonnegative : 0 ≤ cost.val) (width : cost.val < 4096) :
    BitVec.ofNat 64 cost.val.toNat = cost.bv.signExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [← imm12_pos cost nonnegative width]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, cost_toNat cost nonnegative]
  have small : cost.val.toNat < 2 ^ 12 := by omega
  rw [Nat.mod_eq_of_lt small]

theorem X86Layout.reduction {ops code address m next cpu cost taken}
    (layout : X86Layout ops code address) (matched : X86Match address m cpu)
    (step : MachReduction ops 14#u8 cost m taken next) :
    ∃ last, X86Reduction code cpu cost.val.toNat taken last ∧ X86Match address next last := by
  obtain ⟨first, fetched, nextAddress, _, decoded⟩ := layout.straight _ _ step.debit trivial
  obtain ⟨label, atBranch, finish⟩ := step.branch
  obtain ⟨second, a, b, c, d, fetchedBranch, decodedBranch, fallthrough, target⟩ := layout.jcc _ _ _ atBranch
  let word := BitVec.ofNat 64 cost.val.toNat
  let mid := (cpu.alu .Sub 14 word).adv first.length
  let logical := machDebit 14#u8 cost m
  have wordCorrect : word = cost.bv.signExtend 64 := cost_word cost (le_of_lt step.positive) step.width
  have rel : RegsRelX86 logical mid := by
    have proved := x86_alu_rel matched.2 .Sub 14#u8 (by decide) word first.length
    have reg : (14#u8).bv.setWidth 4 = 14 := by decide
    simpa only [logical, mid, machDebit, effOp, effAluRI, effAluRI3, reg, wordCorrect, RegsRelX86,
      MState.adv] using proved
  have midPc : mid.pc = address (m.pc + 1) := by
    change cpu.pc + first.length = address (m.pc + 1)
    rw [nextAddress, matched.1]
  have condition := x86_condition rel step.condition
  change x86CondHolds mid.flags 14 = some taken at condition
  have branchDecoded : decodeX86 (second.map (·.bv)) =
      some ⟨0, false, [0x0F, 0x8E], 0, none, [a, b, c, d]⟩ := decodedBranch
  have common (last : X86St) (branch : ExecX86 second.length mid
      ⟨0, false, [0x0F, 0x8E], 0, none, [a, b, c, d]⟩ last) :
      X86Reduction code cpu cost.val.toNat taken last := by
    have width := step.width
    refine ⟨first, second, (BeamcProofs.X86.immForm cost).1, (BeamcProofs.X86.immForm cost).2, a, b, c, d,
      by omega, ?_, matched.1.symm ▸ fetched, decoded cost rfl, ?_, branchDecoded, condition, branch⟩
    · change x86Imm (BeamcProofs.X86.immForm cost).1 (BeamcProofs.X86.immForm cost).2 = some word
      rw [wordCorrect]
      exact x86_immForm cost
    · change X86BytesAt code mid.pc second
      exact midPc.symm ▸ fetchedBranch
  cases taken with
  | false =>
    change next = logical.adv at finish
    subst next
    refine ⟨mid.adv second.length, common _ (ExecX86.jccNot (by decide) condition), ?_, rel⟩
    change mid.pc + second.length = address (m.pc + 1 + 1)
    rw [midPc, fallthrough]
  | true =>
    obtain ⟨dst, found, rfl⟩ := finish
    have correct := target dst found
    rw [← midPc] at correct
    exact ⟨{ mid with pc := address dst }, common _ (ExecX86.jccTaken (by decide) condition correct), rfl, rel⟩

theorem A64Layout.reduction {ops code address pending m next cpu cost taken}
    (layout : A64Layout ops code address pending) (phase : pending m.pc = none)
    (matched : A64FusedMatch address pending m cpu)
    (step : MachReduction ops 27#u8 cost m taken next) :
    ∃ last, A64Reduction code cpu cost.val.toNat taken last ∧ A64FusedMatch address pending next last := by
  obtain ⟨words, fetched, nextAddress, _, decoded⟩ := layout.straight _ _ step.debit trivial
  have nonnegative : 0 ≤ cost.val := le_of_lt step.positive
  obtain ⟨word, rfl, decodedSub⟩ := decoded phase cost rfl nonnegative step.width
  obtain ⟨label, atBranch, finish⟩ := step.branch
  obtain ⟨_, afterBranch, branchWord, disp, fetchedBranch, decodedBranch, fallthrough, target⟩ :=
    layout.jcc _ _ _ atBranch
  let imm := cost.bv.setWidth 12
  let mid : A64St := { cpu with
    pc := cpu.pc + 4
    x := Function.update cpu.x 27 (cpu.x 27 - imm.setWidth 64)
    nzcv := subFlags (cpu.x 27) (imm.setWidth 64) }
  let logical := machDebit 27#u8 cost m
  have ordinary := (a64_fused_match_boundary phase).mp matched
  have reg : A64Reg 27 := by unfold A64Reg; decide
  have rel : RegsRel logical mid := by
    have orig := ordinary.2.regs 27 reg
    have immCorrect : imm.setWidth 64 = cost.bv.signExtend 64 := imm12_pos cost nonnegative step.width
    let rhs := cost.bv.signExtend 64
    have updated := rel_write ordinary.2 reg (m.regs 27 - rhs) (some (m.regs 27, rhs))
      (subFlags (m.regs 27) rhs) (by intro _ _ eq; cases eq; rfl)
    apply rel_congr updated
    · simp only [mid, orig, immCorrect, rhs]
    · simp only [mid, orig, immCorrect, rhs]
  have midPc : mid.pc = address (m.pc + 1) := by
    change cpu.pc + 4 = address (m.pc + 1)
    rw [ordinary.1]
    simpa using nextAddress.symm
  have condition := a64_condition rel step.condition
  change condHolds mid.nzcv 13 = taken at condition
  have costNat : cost.val.toNat = imm.toNat := by
    have bounded := step.width
    change _ = (cost.bv.setWidth 12).toNat
    rw [BitVec.toNat_setWidth, cost_toNat cost nonnegative, Nat.mod_eq_of_lt (by omega)]
  have common (last : A64St) (branch : ExecA64 mid (.bcond 13 disp) last) :
      A64Reduction code cpu cost.val.toNat taken last := by
    refine ⟨imm, disp, word, branchWord, costNat, ordinary.1.symm ▸ codeAt_head fetched, decodedSub,
      ?_, decodedBranch, condition.symm, branch⟩
    change fetch32 code mid.pc = some branchWord
    exact midPc.symm ▸ fetchedBranch
  cases taken with
  | false =>
    change next = logical.adv at finish
    subst next
    refine ⟨mid.adv, common _ (.bcondNot condition), (a64_fused_match_boundary afterBranch).mpr ⟨?_, rel⟩⟩
    change mid.pc + 4 = address (m.pc + 1 + 1)
    rw [midPc, fallthrough]
  | true =>
    obtain ⟨dst, found, rfl⟩ := finish
    have correct := target dst found
    rw [← midPc] at correct
    exact ⟨{ mid with pc := address dst }, common _ (.bcondTaken condition correct),
      (a64_fused_match_boundary (layout.label _ _ found).1).mpr ⟨rfl, rel⟩⟩

end BeamcProofs.Sim
