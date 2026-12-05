import BeamcProofs.Sim.MachToIsa.ChargedLayout
import BeamcProofs.Sim.SsaToMach.FullTrace

namespace BeamcProofs.Sim.SsaToMach.CheckedControl

open Aeneas.Std beamc_core
open BeamcProofs.Spec FullMachine
open Opt.FullPassSound (eraseYields)

/-- The check debits the pinned register and branches to the local cold entry. -/
def reductionOps (reg : U8) (cost : I32) (cold : U32) : List mach.MachOp :=
  [.AluRI .Sub reg cost, .Jcc .Le cold]

/-- Forward branches with no parameter copies read a word holding a boolean. -/
def branchOps (reg : U8) (yes no : U32) : List mach.MachOp :=
  [.CmpRI reg 0#i32, .Jcc .Ne yes, .Jmp no]

private theorem instruction {ops chunk rest : List mach.MachOp} {pc offset : Nat} {op : mach.MachOp}
    (compiled : ops.drop pc = chunk ++ rest)
    (found : chunk[offset]? = some op) : ops[pc + offset]? = some op := by
  rw [← List.getElem?_drop, compiled, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

/-- The emitted instructions realize either arm of the Mach reduction check. -/
theorem reduction {ops rest : List mach.MachOp} {m : MState} {reg : U8} {cost : I32}
    {cold : U32} {target : Nat} {taken : Bool}
    (compiled : ops.drop m.pc = reductionOps reg cost cold ++ rest)
    (coldAt : LabelAt ops cold target)
    (positive : 0 < cost.val) (fits : cost.val < 4096)
    (tested : (machDebit reg cost m).condition .Le = some taken) :
    MachReduction ops reg cost m taken
      (if taken then (machDebit reg cost m).goto target else (machDebit reg cost m).adv) := by
  refine ⟨positive, fits, instruction (offset := 0) compiled rfl, ⟨cold, instruction (offset := 1) compiled rfl, ?_⟩,
    tested⟩
  cases taken
  · rfl
  · exact ⟨target, coldAt, rfl⟩

/-- The native check branches when spending reaches zero. The source yields
only when the current budget is insufficient. Both checks have the same
language trace, and their yield observations agree away from equality. A
taken branch ends at the cold entry before any budget replenishment. -/
theorem source_reduction {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {layout : FullTrace.Placement} {s : FullMachine.State World}
    {ops rest : List mach.MachOp} {m : MState} {reg : U8} {cost : I32}
    {cold : U32} {target : Nat}
    (read : (p.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.checkReductions cost.val.toNat)))
    (compiled : ops.drop m.pc = reductionOps reg cost cold ++ rest)
    (coldAt : LabelAt ops cold target)
    (positive : 0 < cost.val) (fits : cost.val < 4096)
    (counter : (m.regs reg.val).toInt = s.process.reds) :
    let taken := decide (s.process.reds ≤ cost.val.toNat)
    ∃ trace, FullTrace.step runtime p layout s = .next trace (s.charge runtime cost.val.toNat).2.advance ∧
      MachReduction ops reg cost m taken
        (if taken then (machDebit reg cost m).goto target else (machDebit reg cost m).adv) ∧
      eraseYields trace = eraseYields (yieldTrace taken) ∧
      (s.process.reds ≠ cost.val.toNat → trace = yieldTrace taken) := by
  let taken := decide (s.process.reds ≤ cost.val.toNat)
  let yielded := decide (s.process.reds < cost.val.toNat)
  have signed : (cost.bv.signExtend 64).toInt = cost.val := by
    rw [BitVec.toInt_signExtend]
    change cost.val.bmod (2 ^ 32) = cost.val
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  have condition : (machDebit reg cost m).condition .Le = some taken := by
    change some (decide ((m.regs reg.val).toInt ≤ (cost.bv.signExtend 64).toInt)) = some taken
    rw [counter, signed]
    have agrees : ((s.process.reds : Int) ≤ cost.val) ↔ s.process.reds ≤ cost.val.toNat := by omega
    simp only [taken, agrees]
  have source : FullTrace.step runtime p layout s =
      .next (yieldTrace yielded) (s.charge runtime cost.val.toNat).2.advance := by
    rw [FullTrace.step_correct]
    change (match (p.blocks s.currentModule)[s.frame.point.pc]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime p s block) = _
    rw [read]
    by_cases low : s.process.reds < cost.val.toNat
    all_goals simp [FullSsa.exec, FullSsa.execTerm, FullMachine.State.charge, Spec.charge, yieldTrace, yielded, low]
  refine ⟨_, source, reduction compiled coldAt positive fits condition, ?_, ?_⟩
  · have quiet (b : Bool) : eraseYields (yieldTrace b) = [] := by cases b <;> rfl
    exact (quiet yielded).trans (quiet taken).symm
  · intro different
    have agrees : s.process.reds < cost.val.toNat ↔ s.process.reds ≤ cost.val.toNat := by omega
    simp only [yielded, agrees]

/-- A supported forward conditional selects the same successor in the source
and in the emitted compare, conditional jump, and fallthrough jump. -/
theorem source_branch {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {layout : FullTrace.Placement} {s : FullMachine.State World} {condition : FullSsa.Operand}
    {yes no : Nat} {value : Bool} {ops rest : List mach.MachOp} {m : MState}
    {reg : U8} {yesLabel noLabel : U32} {yesPc noPc : Nat}
    (read : (p.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.condBr condition ⟨yes, []⟩ ⟨no, []⟩)))
    (tested : condition.read s.frame.regs = some (.bool value))
    (yesForward : s.frame.point.pc < yes) (noForward : s.frame.point.pc < no)
    (compiled : ops.drop m.pc = branchOps reg yesLabel noLabel ++ rest)
    (tracked : IsGpr reg) (encoded : m.regs reg.val = boolWord value)
    (yesAt : LabelAt ops yesLabel yesPc) (noAt : LabelAt ops noLabel noPc) :
    FullTrace.step runtime p layout s = .next [] (s.atPc (if value then yes else no)) ∧
      ∃ next, Mach.Star (Sim.machLTS ops) m [] next ∧ next.pc = (if value then yesPc else noPc) := by
  constructor
  · rw [FullTrace.step_correct]
    change (match (p.blocks s.currentModule)[s.frame.point.pc]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime p s block) = _
    rw [read]
    have forward : ¬ (if value then yes else no) ≤ s.frame.point.pc := by
      cases value <;> simp_all
    cases value <;> simp_all [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, FullMachine.jump,
      FullMachine.State.withRegs, FullMachine.State.atPc]
  · let mid := (m.setFlags (some (m.regs reg.val, 0))).adv
    have compare : (Sim.machLTS ops).step m none mid :=
      ⟨rfl, .cmpRI (instruction (offset := 0) compiled rfl) tracked⟩
    have conditional : ops[mid.pc]? = some (.Jcc .Ne yesLabel) :=
      instruction (offset := 1) compiled rfl
    have alternate : ops[mid.adv.pc]? = some (.Jmp noLabel) :=
      instruction (offset := 2) compiled rfl
    have conditionHolds : mid.condition .Ne = some value := by
      change cmpCond .Ne (m.regs reg.val) 0 = some value
      rw [encoded]
      cases value <;> rfl
    cases value
    · have skipped : (Sim.machLTS ops).step mid none mid.adv :=
        ⟨rfl, .jccNot conditional conditionHolds⟩
      have jumped : (Sim.machLTS ops).step mid.adv none (mid.adv.goto noPc) :=
        ⟨rfl, .jmp alternate noAt⟩
      exact ⟨_, .step compare (.step skipped (.step jumped (.refl _))), rfl⟩
    · have jumped : (Sim.machLTS ops).step mid none (mid.goto yesPc) :=
        ⟨rfl, .jccTaken conditional conditionHolds yesAt⟩
      exact ⟨_, .step compare (.step jumped (.refl _)), rfl⟩

end BeamcProofs.Sim.SsaToMach.CheckedControl
