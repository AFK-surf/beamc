import BeamcProofs.Mach.SelectFunction
import BeamcProofs.Mach.SelectBranchWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep IsGpr LabelAt cmpCond)
open BeamcProofs.Spec.Mach (Star)

abbrev stackRegister := mach.X86_REGS.sp
abbrev frame := (8#u32 : U32)

def resultValue (m : MState) : BitVec 64 :=
  if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2

private abbrev Run := functionLTS .LinuxX86_64 stackRegister rawRows

private theorem step {m next : MState} (h : MachStep rawRows m next) :
    Star Run m [] next :=
  .single (e := none) ⟨rfl, .localStep h⟩

theorem raw_entry (m : MState) (entry : m.pc = 0) :
    ∃ last, Star Run m [] last ∧
      rawRows[last.pc]? = some (.FrameExit frame) ∧
      rawRows[last.pc + 1]? = some .Ret ∧
      let exited := (frameEffect .LinuxX86_64 stackRegister false frame last).adv
      exited.regs 0 = resultValue m ∧ exited.mem = m.mem := by
  let entered := (frameEffect .LinuxX86_64 stackRegister true frame m).adv
  let first := (entered.set 1 (entered.regs 7)).adv
  let second := (first.set 0 (first.regs 6)).adv
  let checked := (second.adv.setFlags
    (some (second.adv.regs (1#u8 : U8).val, (0#i32 : I32).bv.signExtend 64))).adv
  have enter : FunctionStep .LinuxX86_64 stackRegister rawRows m entered :=
    .enterFrame (by unfold mach.MAX_FRAME_BYTES; scalar_tac) (by rw [entry]; rfl)
  have enteredAt : entered.pc = 1 := by
    change (frameEffect .LinuxX86_64 stackRegister true frame m).pc + 1 = 1
    rw [frameEffect_pc, entry]
  have moveFirst : MachStep rawRows entered first :=
    .movRR (d := 1#u8) (s := 7#u8) (by rw [enteredAt]; rfl)
      (by change (1 : Nat) < 32; decide) (by change (7 : Nat) < 32; decide)
  have firstAt : first.pc = 2 := by
    change entered.pc + 1 = 2
    rw [enteredAt]
  have moveSecond : MachStep rawRows first second :=
    .movRR (d := 0#u8) (s := 6#u8) (by rw [firstAt]; rfl)
      (by change (0 : Nat) < 32; decide) (by change (6 : Nat) < 32; decide)
  have secondAt : second.pc = 3 := by
    change first.pc + 1 = 3
    rw [firstAt]
  have label : MachStep rawRows second second.adv :=
    .label (l := 0#u32) (by rw [secondAt]; rfl)
  have compare : MachStep rawRows second.adv checked :=
    MachStep.cmpRI (ops := rawRows) (m := second.adv) (a := 1#u8) (imm := 0#i32)
      (by change rawRows[second.pc + 1]? = _; rw [secondAt]; rfl)
      (by change (1 : Nat) < 32; decide)
  have checkedAt : checked.pc = 5 := by
    change second.pc + 1 + 1 = 5
    rw [secondAt]
  have atBranch : rawRows[checked.pc]? = some (.Jcc .Ne 1#u32) := by rw [checkedAt]; rfl
  have condition : checked.condition .Ne = some (decide (m.regs 7 ≠ 0#64)) := by
    simp [checked, second, first, entered, MState.condition, MState.setFlags,
      MState.adv, MState.set, cmpCond, frameEffect, stackRegister, mach.X86_REGS]
  have frameTrace : Star Run m [] entered := .single (e := none) ⟨rfl, enter⟩
  have entryTrace : Star Run m [] checked :=
    frameTrace.trans
      ((step moveFirst).trans ((step moveSecond).trans ((step label).trans (step compare))))
  by_cases zero : m.regs 7 = 0#64
  · have untaken : MachStep rawRows checked checked.adv :=
      .jccNot atBranch (by simpa [zero] using condition)
    have labelAt : LabelAt rawRows 2#u32 checked.adv.pc := by
      change LabelAt rawRows 2#u32 (checked.pc + 1)
      rw [checkedAt]
      rfl
    let last := checked.adv.adv
    refine ⟨last, entryTrace.trans ((step untaken).trans (step (.label labelAt))), ?_, ?_, ?_⟩
    · change rawRows[checked.pc + 1 + 1]? = _
      rw [checkedAt]
      rfl
    · change rawRows[checked.pc + 1 + 1 + 1]? = _
      rw [checkedAt]
      rfl
    · simp [last, checked, second, first, entered, resultValue, zero, frameEffect, stackRegister,
        mach.X86_REGS, MState.adv, MState.set, MState.setFlags]
  · let dest := checked.goto 9
    let body := dest.adv
    let last := ((body.set 0 (body.regs 0 - body.regs 2)).setFlags
      (some (body.regs 0, body.regs 2))).adv
    have jump : MachStep rawRows checked dest :=
      .jccTaken atBranch (by simpa [zero] using condition) (k := 9) rfl
    have labelStep : MachStep rawRows dest body := .label (l := 1#u32) rfl
    have subtract : MachStep rawRows body last :=
      .aluRR (op := .Sub) (d := 0#u8) (s := 2#u8) rfl
        (by change (0 : Nat) < 32; decide) (by change (2 : Nat) < 32; decide)
    refine ⟨last, entryTrace.trans ((step jump).trans ((step labelStep).trans (step subtract))), rfl, rfl, ?_⟩
    simp [last, body, dest, checked, second, first, entered, resultValue, zero, frameEffect,
      stackRegister, mach.X86_REGS, MState.goto, MState.adv, MState.set, MState.setFlags]

end BeamcProofs.Mach.SelectRefinement.BranchWitness
