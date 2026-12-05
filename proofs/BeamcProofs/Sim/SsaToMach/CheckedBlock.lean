import BeamcProofs.Sim.SsaToMach.CheckedReturn
import BeamcProofs.Sim.SsaToMach.ReductionPlacement
import BeamcCore.Abi.Funs

/-!
A forward FullSsa entry region with a placed reduction check, a conditional
terminator, and two integer return arms. Selection materializes known integer
expressions in the result register. The cold label is a modeled call boundary
for Yield: scheduling and reload happen there, then the emitted jump rejoins
the ordinary path. The Lean selection does not invoke the Rust selector.
-/

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std beamc_core
open BeamcProofs.Spec FullMachine
open Opt.FullPassSound (eraseYields)

structure Site (p : FullSsa.Program) (runtime : Runtime World) (entry : FullMachine.State World) where
  cost : I32
  positive : 0 < cost.val
  encodable : cost.val < 4096
  check : (p.blocks entry.currentModule)[entry.frame.point.pc]? =
    some (.control (.checkReductions cost.val.toNat))
  condition : FullSsa.Operand
  yes : Nat
  no : Nat
  yesForward : entry.frame.point.pc + 1 < yes
  noForward : entry.frame.point.pc + 1 < no
  branch : (p.blocks entry.currentModule)[entry.frame.point.pc + 1]? =
    some (.control (.condBr condition ⟨yes, []⟩ ⟨no, []⟩))
  yesReturn : CheckedReturn.Site p ((entry.charge runtime cost.val.toNat).2.atPc yes)
  noReturn : CheckedReturn.Site p ((entry.charge runtime cost.val.toNat).2.atPc no)

def Site.ops (site : Site p runtime entry) (reds : U8) : Slice mach.MachOp :=
  Slice.from (CheckedControl.reductionOps reds site.cost 1#u32 ++ [.Label 0#u32] ++
    CheckedControl.branchOps 1#u8 2#u32 3#u32 ++
    [.Label 1#u32, .Jmp 0#u32,
     .Label 2#u32, .MovRI 0#u8 site.yesReturn.word, .Jmp 4#u32,
     .Label 3#u32, .MovRI 0#u8 site.noReturn.word, .Jmp 4#u32, .Label 4#u32])
    (by change 15 ≤ Usize.max; scalar_tac)

def Site.word (site : Site p runtime entry) (condition : Bool) : U64 :=
  if condition then site.yesReturn.word else site.noReturn.word

/-- Scheduling reloads the pinned counter from the next slice. The call
boundary models preservation of the live state in this integer-only region. -/
def refill (reds : U8) (cold : MState) : MState :=
  (cold.set reds.val abi.CONTEXT_REDS.bv).setFlags none

private theorem goto_self {m : MState} {pc : Nat} (h : m.pc = pc) :
    m.goto pc = m := by
  cases m
  cases h
  rfl

private theorem rejoin (site : Site p runtime entry) {reds : U8} {m : MState}
    (position : m.pc = 6) :
    Mach.Star (Sim.machLTS (site.ops reds).val) m [] (m.goto 2) := by
  have atCold : (site.ops reds).val[m.pc]? = some (.Label 1#u32) := by rw [position]; rfl
  have atJump : (site.ops reds).val[m.adv.pc]? = some (.Jmp 0#u32) := by
    change (site.ops reds).val[m.pc + 1]? = _
    rw [position]
    rfl
  have labelStep : (Sim.machLTS (site.ops reds).val).step m none m.adv :=
    ⟨rfl, .label atCold⟩
  have jumpStep : (Sim.machLTS (site.ops reds).val).step m.adv none (m.goto 2) :=
    ⟨rfl, .jmp atJump (show LabelAt _ 0#u32 2 from rfl)⟩
  exact .step labelStep (.step jumpStep (.refl _))

private theorem returnArm (site : Site p runtime entry) {reds : U8} (value : Bool)
    {m : MState} (position : m.pc = (if value then 8 else 11)) :
    ∃ last, Mach.Star (Sim.machLTS (site.ops reds).val) m [] last ∧
      last.pc = 14 ∧ last.regs 0 = (site.word value).bv := by
  have atLabel : (site.ops reds).val[m.pc]? = some (.Label (if value then 2#u32 else 3#u32)) := by
    rw [position]
    cases value <;> rfl
  have atMove : (site.ops reds).val[m.adv.pc]? = some (.MovRI 0#u8 (site.word value)) := by
    change (site.ops reds).val[m.pc + 1]? = _
    rw [position]
    cases value <;> rfl
  let moved := (m.adv.set 0 (site.word value).bv).adv
  have atJump : (site.ops reds).val[moved.pc]? = some (.Jmp 4#u32) := by
    change (site.ops reds).val[m.pc + 1 + 1]? = _
    rw [position]
    cases value <;> rfl
  have jump : (Sim.machLTS (site.ops reds).val).step moved none (moved.goto 14) :=
    ⟨rfl, .jmp atJump (show LabelAt _ 4#u32 14 from rfl)⟩
  have labelStep : (Sim.machLTS (site.ops reds).val).step m none m.adv :=
    ⟨rfl, .label atLabel⟩
  have moveStep : (Sim.machLTS (site.ops reds).val).step m.adv none moved :=
    ⟨rfl, .movRI (d := 0#u8) atMove (by unfold IsGpr; decide)⟩
  refine ⟨moved.goto 14, .step labelStep (.step moveStep (.step jump (.refl _))), rfl, ?_⟩
  simp [moved, MState.goto, MState.adv, MState.set, Function.update]

/-- The charged check, branch and return are derived from exact FullSsa rows.
The source budget and native counter are related on entry. After scheduling
they follow their respective refill rules. -/
theorem Site.execute (site : Site p runtime entry) (placement : FullTrace.Placement)
    {reds : U8} {m : MState} {value : Bool}
    (initial : m.pc = 0)
    (counter : (m.regs reds.val).toInt = entry.process.reds)
    (counterReg : reds.val ≠ 1)
    (tested : site.condition.read entry.frame.regs = some (.bool value))
    (encoded : m.regs 1 = boolWord value) :
    let taken := decide (entry.process.reds ≤ site.cost.val.toNat)
    ∃ trace debit last,
      TracedStep.run (FullTrace.step runtime p placement) 4 entry =
        (trace ++ [.evReturn (.int (site.word value).bv.toInt)],
          some (.inl (.returned (.int (site.word value).bv.toInt)))) ∧
      MachReduction (site.ops reds).val reds site.cost m taken debit ∧
      (if taken then debit.pc = 6 else debit.pc = 2) ∧
      Mach.Star (Sim.machLTS (site.ops reds).val) (if taken then refill reds debit else debit) [] last ∧
      last.pc = 14 ∧ last.regs 0 = (site.word value).bv ∧
      eraseYields trace = eraseYields (yieldTrace taken) ∧
      (entry.process.reds ≠ site.cost.val.toNat → trace = yieldTrace taken) := by
  let taken := decide (entry.process.reds ≤ site.cost.val.toNat)
  let debited := machDebit reds site.cost m
  let debit := if taken then debited.goto 6 else debited.adv
  let checked := (entry.charge runtime site.cost.val.toNat).2.advance
  let start := if taken then refill reds debit else debit
  let branch := start.goto 2
  let compare := branch.adv
  have checkOps : (site.ops reds).val.drop m.pc =
      CheckedControl.reductionOps reds site.cost 1#u32 ++ (site.ops reds).val.drop 2 := by rw [initial]; rfl
  obtain ⟨trace, checkStep, reduction, quiet, exactTrace⟩ := CheckedControl.source_reduction
    (runtime := runtime) (layout := placement) (target := 6)
    site.check checkOps (show LabelAt _ 1#u32 6 from rfl) site.positive site.encodable counter
  have debitPc : (if taken then debit.pc = 6 else debit.pc = 2) := by
    cases h : taken <;> simp [debit, h, debited, machDebit, effOp, effAluRI, effAluRI3,
      MState.adv, MState.goto, MState.setFlags, MState.set, initial]
  have startPc : start.pc = if taken then 6 else 2 := by
    cases h : taken <;> simpa [start, h, refill, MState.set, MState.setFlags] using debitPc
  have coldPath : Mach.Star (Sim.machLTS (site.ops reds).val) start [] branch := by
    cases h : taken
    · have atResume : start.pc = 2 := by simpa [h] using startPc
      unfold branch
      rw [goto_self atResume]
      exact .refl _
    · exact rejoin site (by simpa [h] using startPc)
  have throughLabel : (Sim.machLTS (site.ops reds).val).step branch none compare :=
    ⟨rfl, .label (show (site.ops reds).val[2]? = some (.Label 0#u32) from rfl)⟩
  have actualWord : compare.regs 1 = boolWord value := by
    cases h : taken <;> simpa [compare, branch, start, debit, h, refill, MState.goto, MState.adv,
      debited, machDebit, effOp, effAluRI, effAluRI3, MState.setFlags, MState.set, Function.update,
      Ne.symm counterReg] using encoded
  have consume : (site.ops reds).val.drop compare.pc =
      CheckedControl.branchOps 1#u8 2#u32 3#u32 ++ (site.ops reds).val.drop 6 := rfl
  obtain ⟨branchStep, arm, branchPath, armPc⟩ := CheckedControl.source_branch
    (runtime := runtime) (layout := placement) (s := checked)
    (yesPc := 8) (noPc := 11) site.branch tested site.yesForward site.noForward consume
    (by unfold IsGpr; decide) actualWord (show LabelAt _ 2#u32 8 from rfl) (show LabelAt _ 3#u32 11 from rfl)
  obtain ⟨last, returned, lastPc, result⟩ := returnArm site value armPc
  have path := star_trans0 coldPath (star_trans0 (star_one throughLabel) (star_trans0 branchPath returned))
  refine ⟨trace, debit, last, ?_, reduction, debitPc, path, lastPc, result, quiet, exactTrace⟩
  change FullTrace.step runtime p placement entry = .next trace checked at checkStep
  cases value
  · change FullTrace.step runtime p placement checked =
      .next [] ((entry.charge runtime site.cost.val.toNat).2.atPc site.no) at branchStep
    simp [TracedStep.run, checkStep, branchStep, site.noReturn.compute runtime placement,
      site.noReturn.finish runtime placement, Site.word]
  · change FullTrace.step runtime p placement checked =
      .next [] ((entry.charge runtime site.cost.val.toNat).2.atPc site.yes) at branchStep
    simp [TracedStep.run, checkStep, branchStep, site.yesReturn.compute runtime placement,
      site.yesReturn.finish runtime placement, Site.word]

end BeamcProofs.Sim.SsaToMach.CheckedBlock
