import BeamcProofs.Sim.MachToIsa.ChargedLayout
import BeamcProofs.Sim.SsaToMach.FullTrace
import BeamcProofs.Sim.SsaToMach.ReductionPlacement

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

/-- The FullSsa trace records the full cost, before native immediate clipping. -/
theorem charge_step {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {layout : FullTrace.Placement} {s : FullMachine.State World} {cost : Nat}
    (read : (p.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.checkReductions cost))) :
    FullTrace.step runtime p layout s =
      .next (yieldTrace (decide (s.process.reds < cost))) (s.charge runtime cost).2.advance := by
  rw [FullTrace.step_correct]
  change (match (p.blocks s.currentModule)[s.frame.point.pc]? with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime p s block) = _
  rw [read]
  by_cases low : s.process.reds < cost
  all_goals simp [FullSsa.exec, FullSsa.execTerm, FullMachine.State.charge, Spec.charge, yieldTrace, low]

private theorem debit_condition {m : MState} {reg : U8} {cost : I32} {budget : Nat}
    (positive : 0 < cost.val) (fits : cost.val < 4096)
    (counter : (m.regs reg.val).toInt = budget) :
    (machDebit reg cost m).condition .Le = some (decide (budget ≤ cost.val.toNat)) := by
  have signed : (cost.bv.signExtend 64).toInt = cost.val := by
    rw [BitVec.toInt_signExtend]
    change cost.val.bmod (2 ^ 32) = cost.val
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  change some (decide ((m.regs reg.val).toInt ≤ (cost.bv.signExtend 64).toInt)) = _
  rw [counter, signed]
  have agrees : ((budget : Int) ≤ cost.val) ↔ budget ≤ cost.val.toNat := by omega
  simp only [agrees]

private theorem erase_yield (b : Bool) : eraseYields (yieldTrace b) = [] := by
  cases b <;> rfl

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
  refine ⟨_, charge_step read, reduction compiled coldAt positive fits
    (debit_condition positive fits counter), ?_, ?_⟩
  · exact (erase_yield yielded).trans (erase_yield taken).symm
  · intro different
    have agrees : s.process.reds < cost.val.toNat ↔ s.process.reds ≤ cost.val.toNat := by omega
    simp only [agrees]

/-- Source charging consumes the full placed cost. The native check spends
4095 when that cost exceeds its immediate field. Their scheduling observations
can differ, while the language traces agree after erasure. -/
theorem source_reduction_clamped {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {layout : FullTrace.Placement} {s : FullMachine.State World}
    {ops rest : List mach.MachOp} {m : MState} {reg : U8} {cost : Nat}
    {cold : U32} {target : Nat}
    (large : 4095 < cost)
    (read : (p.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.checkReductions cost)))
    (compiled : ops.drop m.pc = reductionOps reg (ReductionPlacement.debitImmediate cost) cold ++ rest)
    (coldAt : LabelAt ops cold target)
    (counter : (m.regs reg.val).toInt = s.process.reds) :
    let debit := ReductionPlacement.debitImmediate cost
    let taken := decide (s.process.reds ≤ 4095)
    ∃ trace, FullTrace.step runtime p layout s = .next trace (s.charge runtime cost).2.advance ∧
      debit.val = 4095 ∧
      MachReduction ops reg debit m taken
        (if taken then (machDebit reg debit m).goto target else (machDebit reg debit m).adv) ∧
      eraseYields trace = eraseYields (yieldTrace taken) := by
  have immediate : (ReductionPlacement.debitImmediate cost).val = 4095 := by
    rw [ReductionPlacement.debitImmediate_val, ReductionPlacement.emittedCost_large (by omega)]
    rfl
  have positive : 0 < (ReductionPlacement.debitImmediate cost).val := by rw [immediate]; decide
  have fits : (ReductionPlacement.debitImmediate cost).val < 4096 := by rw [immediate]; decide
  have tested := debit_condition positive fits counter
  rw [immediate] at tested
  exact ⟨_, charge_step read, immediate, reduction compiled coldAt positive fits tested,
    (erase_yield _).trans (erase_yield _).symm⟩

/-- The emitted reduction immediate is positive for every positive source
check. The language traces agree even when the native charge is capped. -/
theorem source_reduction_placed {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {layout : FullTrace.Placement} {s : FullMachine.State World}
    {ops rest : List mach.MachOp} {m : MState} {reg : U8} {cost : Nat}
    {cold : U32} {target : Nat}
    (positive : 0 < cost)
    (read : (p.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.checkReductions cost)))
    (compiled : ops.drop m.pc = reductionOps reg (ReductionPlacement.debitImmediate cost) cold ++ rest)
    (coldAt : LabelAt ops cold target)
    (counter : (m.regs reg.val).toInt = s.process.reds) :
    let debit := ReductionPlacement.debitImmediate cost
    let taken := decide (s.process.reds ≤ ReductionPlacement.emittedCost cost)
    ∃ trace, FullTrace.step runtime p layout s = .next trace (s.charge runtime cost).2.advance ∧
      MachReduction ops reg debit m taken
        (if taken then (machDebit reg debit m).goto target else (machDebit reg debit m).adv) ∧
      eraseYields trace = eraseYields (yieldTrace taken) := by
  let debit := ReductionPlacement.debitImmediate cost
  have amount : debit.val.toNat = ReductionPlacement.emittedCost cost := by
    rw [ReductionPlacement.debitImmediate_val]
    rfl
  obtain ⟨charged, small⟩ := ReductionPlacement.emittedCost_positive positive
  have nativePositive : 0 < debit.val := by omega
  have nativeSmall : debit.val < 4096 := by omega
  have tested := debit_condition nativePositive nativeSmall counter
  rw [amount] at tested
  exact ⟨_, charge_step read, reduction compiled coldAt nativePositive nativeSmall tested,
    (erase_yield _).trans (erase_yield _).symm⟩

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
