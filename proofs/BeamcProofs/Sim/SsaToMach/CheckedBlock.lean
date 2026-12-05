import BeamcProofs.Sim.SsaToMach.CheckedReturn
import BeamcProofs.Sim.SsaToMach.ReductionPlacement
import BeamcCore.Abi.Funs
import BeamcProofs.Sim.SsaToMach.ColdStack

/-!
A forward FullSsa entry region with a placed reduction check, a conditional
terminator, and two integer return arms. Selection materializes known integer
expressions in the result register. The cold fragment saves its sole live
caller-saved word to the stack, crosses the modeled Yield boundary, and
reloads it before jumping back. The Lean selection does not invoke the Rust
selector.
-/

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std beamc_core
open BeamcProofs.Spec FullMachine
open Opt.FullPassSound (eraseYields)

structure SiteBody (p : FullSsa.Program) (runtime : Runtime World) (entry : FullMachine.State World) where
  cost : U32
  positive : 0 < cost.val
  condition : FullSsa.Operand
  yes : Nat
  no : Nat
  yesForward : entry.frame.point.pc + 1 < yes
  noForward : entry.frame.point.pc + 1 < no
  branch : (p.blocks entry.currentModule)[entry.frame.point.pc + 1]? =
    some (.control (.condBr condition ⟨yes, []⟩ ⟨no, []⟩))
  yesReturn : CheckedReturn.Site p ((entry.charge runtime cost.val).2.atPc yes)
  noReturn : CheckedReturn.Site p ((entry.charge runtime cost.val).2.atPc no)

structure Site (p : FullSsa.Program) (runtime : Runtime World) (entry : FullMachine.State World)
    extends SiteBody p runtime entry where
  check : (p.blocks entry.currentModule)[entry.frame.point.pc]? =
    some (.control (.checkReductions cost.val))

def Site.debit (site : Site p runtime entry) : I32 :=
  ReductionPlacement.debitImmediate site.cost.val

def Site.nativeCost (site : Site p runtime entry) : Nat :=
  ReductionPlacement.emittedCost site.cost.val

theorem Site.debit_val (site : Site p runtime entry) : site.debit.val.toNat = site.nativeCost := by
  rw [Site.debit, ReductionPlacement.debitImmediate_val]
  rfl

def stackReg (reds : U8) : U8 := if reds.val = 27 then 31#u8 else 4#u8

def saveOffset : I32 := 16#i32

def Site.ops (site : Site p runtime entry) (reds : U8) : Slice mach.MachOp :=
  Slice.from (CheckedControl.reductionOps reds site.debit 1#u32 ++ [.Label 0#u32] ++
    CheckedControl.branchOps 1#u8 2#u32 3#u32 ++
    [.Label 1#u32, .Store 1#u8 (stackReg reds) saveOffset, .Load 1#u8 (stackReg reds) saveOffset,
     .Jmp 0#u32,
     .Label 2#u32, .MovRI 0#u8 site.yesReturn.word, .Jmp 4#u32,
     .Label 3#u32, .MovRI 0#u8 site.noReturn.word, .Jmp 4#u32, .Label 4#u32])
    (by change 17 ≤ Usize.max; scalar_tac)

def Site.word (site : Site p runtime entry) (condition : Bool) : U64 :=
  if condition then site.yesReturn.word else site.noReturn.word

/-- The internal BEAM calling convention treats all allocatable GPRs and
FPRs as caller-saved. Include the backend's scratch and link registers. -/
def callerSaved (reds : U8) (r : Nat) : Bool :=
  let registers : List U8 :=
    if reds.val = 27 then
      mach.A64_ALLOC.val ++ mach.A64_FALLOC.val ++ [15#u8, 16#u8, 17#u8, 30#u8, 62#u8, 63#u8]
    else
      mach.X86_ALLOC.val ++ mach.X86_FALLOC.val ++ [10#u8, 11#u8, 46#u8, 47#u8]
  registers.any (fun reg => reg.val == r)

/-- Every caller-saved register may receive an arbitrary value. The stack
pointer stays at the saved frame and the pinned budget gets a fresh slice. -/
def refillReg (reds : U8) (clobber : Nat → BitVec 64) (r : Nat) (old : BitVec 64) : BitVec 64 :=
  if r = reds.val then abi.CONTEXT_REDS.bv
  else if r ≠ (stackReg reds).val && callerSaved reds r then clobber r
  else old

def refill (reds : U8) (clobber : Nat → BitVec 64) (stack : StackWindow)
    (saved : MState) : MState :=
  { saved with
    regs := fun r => refillReg reds clobber r (saved.regs r)
    flags := none
    mulOverflow := none
    mem := coldStack stack (saved.regs (stackReg reds).val) saved.mem }

private theorem stackGpr (reds : U8) : IsGpr (stackReg reds) := by
  unfold stackReg
  split <;> unfold IsGpr <;> decide

theorem refillStack {reds : U8} (clobber : Nat → BitVec 64)
    (stackNe : (stackReg reds).val ≠ reds.val) (old : BitVec 64) :
    refillReg reds clobber (stackReg reds).val old = old := by
  simp [refillReg, stackNe]

private theorem goto_self {m : MState} {pc : Nat} (h : m.pc = pc) :
    m.goto pc = m := by
  cases m
  cases h
  rfl

private def saved (reds : U8) (m : MState) : MState :=
  (m.adv.store64 1 (stackReg reds).val saveOffset).adv

private theorem savePath (site : Site p runtime entry) {reds : U8} {m : MState}
    (position : m.pc = 6) :
    Mach.Star (Sim.machLTS (site.ops reds).val) m [] (saved reds m) := by
  have atCold : (site.ops reds).val[m.pc]? = some (.Label 1#u32) := by rw [position]; rfl
  have labelStep : (Sim.machLTS (site.ops reds).val).step m none m.adv :=
    ⟨rfl, .label atCold⟩
  have storeAt : (site.ops reds).val[m.adv.pc]? = some (.Store 1#u8 (stackReg reds) saveOffset) := by
    change (site.ops reds).val[m.pc + 1]? = _
    rw [position]
    rfl
  have storeStep : (Sim.machLTS (site.ops reds).val).step m.adv none (saved reds m) :=
    ⟨rfl, .store (m := m.adv) (r := 1#u8) (b := stackReg reds) (off := saveOffset)
      storeAt (by unfold IsGpr; decide) (stackGpr reds)⟩
  exact .step labelStep (.step storeStep (.refl _))

private def restored (reds : U8) (m : MState) : MState :=
  (m.load64 1 (stackReg reds).val saveOffset).adv

private theorem restorePath (site : Site p runtime entry) {reds : U8} {m : MState}
    (position : m.pc = 8) :
    Mach.Star (Sim.machLTS (site.ops reds).val) m [] ((restored reds m).goto 2) := by
  have loadAt : (site.ops reds).val[m.pc]? = some (.Load 1#u8 (stackReg reds) saveOffset) := by
    rw [position]
    rfl
  have loadStep : (Sim.machLTS (site.ops reds).val).step m none (restored reds m) :=
    ⟨rfl, .load (m := m) (d := 1#u8) (b := stackReg reds) (off := saveOffset)
      loadAt (by unfold IsGpr; decide) (stackGpr reds)⟩
  have jumpAt : (site.ops reds).val[(restored reds m).pc]? = some (.Jmp 0#u32) := by
    change (site.ops reds).val[m.pc + 1]? = _
    rw [position]
    rfl
  have jumpStep : (Sim.machLTS (site.ops reds).val).step (restored reds m) none ((restored reds m).goto 2) :=
    ⟨rfl, .jmp jumpAt (show LabelAt _ 0#u32 2 from rfl)⟩
  exact .step loadStep (.step jumpStep (.refl _))

private theorem restoredWord (reds : U8) (clobber : Nat → BitVec 64)
    (stack : StackWindow) (m : MState)
    (stackNe : (stackReg reds).val ≠ reds.val) :
    (restored reds (refill reds clobber stack (saved reds m))).regs 1 = m.regs 1 := by
  have addr : (refill reds clobber stack (saved reds m)).addr (stackReg reds).val saveOffset =
      m.addr (stackReg reds).val saveOffset := by
    simp only [MState.addr, refill, saved, MState.adv, MState.store64, refillStack clobber stackNe]
  have read : (refill reds clobber stack (saved reds m)).mem.read64
      (m.addr (stackReg reds).val saveOffset) = m.regs 1 := by
    let sp := m.regs (stackReg reds).val
    change (coldStack stack sp (m.mem.write64 (sp + 16) (m.regs 1))).read64 (sp + 16) = _
    rw [coldStack_read64, Memory.read64_write64_same]
  simp only [restored, MState.adv, MState.load64, MState.set, Function.update_self, addr, read]

private theorem returnArm (site : Site p runtime entry) {reds : U8} (value : Bool)
    {m : MState} (position : m.pc = (if value then 10 else 13)) :
    ∃ last, Mach.Star (Sim.machLTS (site.ops reds).val) m [] last ∧
      last.pc = 16 ∧ last.regs 0 = (site.word value).bv := by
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
  have jump : (Sim.machLTS (site.ops reds).val).step moved none (moved.goto 16) :=
    ⟨rfl, .jmp atJump (show LabelAt _ 4#u32 16 from rfl)⟩
  have labelStep : (Sim.machLTS (site.ops reds).val).step m none m.adv :=
    ⟨rfl, .label atLabel⟩
  have moveStep : (Sim.machLTS (site.ops reds).val).step m.adv none moved :=
    ⟨rfl, .movRI (d := 0#u8) atMove (by unfold IsGpr; decide)⟩
  refine ⟨moved.goto 16, .step labelStep (.step moveStep (.step jump (.refl _))), rfl, ?_⟩
  simp [moved, MState.goto, MState.adv, MState.set, Function.update]

/-- The charged check, branch and return are derived from exact FullSsa rows.
The source budget and native counter are related on entry. After scheduling
they follow their respective refill rules. -/
theorem Site.execute (site : Site p runtime entry) (placement : FullTrace.Placement)
    {reds : U8} {m : MState} {value : Bool}
    (initial : m.pc = 0)
    (counter : (m.regs reds.val).toInt = entry.process.reds)
    (counterReg : reds.val ≠ 1) (stackNe : (stackReg reds).val ≠ reds.val)
    (clobber : Nat → BitVec 64) (stack : StackWindow)
    (tested : site.condition.read entry.frame.regs = some (.bool value))
    (encoded : m.regs 1 = boolWord value) :
    let taken := decide (entry.process.reds ≤ site.nativeCost)
    ∃ trace debit savedState last,
      TracedStep.run (FullTrace.step runtime p placement) 4 entry =
        (trace ++ [.evReturn (.int (site.word value).bv.toInt)],
          some (.inl (.returned (.int (site.word value).bv.toInt)))) ∧
      MachReduction (site.ops reds).val reds site.debit m taken debit ∧
      (if taken then debit.pc = 6 else debit.pc = 2) ∧
      Mach.Star (Sim.machLTS (site.ops reds).val) debit [] savedState ∧
      savedState.pc = (if taken then 8 else 2) ∧
      Mach.Star (Sim.machLTS (site.ops reds).val) (if taken then refill reds clobber stack savedState else savedState) [] last ∧
      last.pc = 16 ∧ last.regs 0 = (site.word value).bv ∧
      eraseYields trace = eraseYields (yieldTrace taken) ∧
      trace = yieldTrace (decide (entry.process.reds < site.cost.val)) := by
  let taken := decide (entry.process.reds ≤ site.nativeCost)
  let debited := machDebit reds site.debit m
  let debit := if taken then debited.goto 6 else debited.adv
  let checked := (entry.charge runtime site.cost.val).2.advance
  let stored := if taken then saved reds debit else debit
  let start := if taken then refill reds clobber stack stored else stored
  let branch := (if taken then restored reds start else start).goto 2
  let compare := branch.adv
  have checkOps : (site.ops reds).val.drop m.pc =
      CheckedControl.reductionOps reds site.debit 1#u32 ++ (site.ops reds).val.drop 2 := by rw [initial]; rfl
  obtain ⟨trace, checkStep, reduction, quiet⟩ := CheckedControl.source_reduction_placed
    (runtime := runtime) (layout := placement) (target := 6)
    site.positive site.check checkOps (show LabelAt _ 1#u32 6 from rfl) counter
  have exactSource := CheckedControl.charge_step (runtime := runtime) (layout := placement) site.check
  rw [checkStep] at exactSource
  have exactTrace := (TracedStep.next.inj exactSource).1
  have debitPc : (if taken then debit.pc = 6 else debit.pc = 2) := by
    cases h : taken <;> simp [debit, h, debited, machDebit, effOp, effAluRI, effAluRI3,
      MState.adv, MState.goto, MState.setFlags, MState.set, initial]
  have storedPc : stored.pc = if taken then 8 else 2 := by
    cases h : taken
    · simpa [stored, h] using debitPc
    · have cold : debit.pc = 6 := by simpa [h] using debitPc
      simp [stored, h, saved, MState.adv, MState.store64, cold]
  have beforeCall : Mach.Star (Sim.machLTS (site.ops reds).val) debit [] stored := by
    cases h : taken
    · simpa [stored, h] using (Mach.Star.refl (L := Sim.machLTS (site.ops reds).val) debit)
    · simpa [stored, h] using savePath site (by simpa [h] using debitPc)
  have afterCall : Mach.Star (Sim.machLTS (site.ops reds).val) start [] branch := by
    cases h : taken
    · have startPc : start.pc = 2 := by simpa [start, h] using storedPc
      unfold branch
      simp only [h, Bool.false_eq_true, ite_false, goto_self startPc]
      exact .refl _
    · have startPc : start.pc = 8 := by simpa [start, h, refill] using storedPc
      simpa [branch, h] using restorePath site startPc
  have throughLabel : (Sim.machLTS (site.ops reds).val).step branch none compare :=
    ⟨rfl, .label (show (site.ops reds).val[2]? = some (.Label 0#u32) from rfl)⟩
  have debitedWord : debit.regs 1 = boolWord value := by
    cases h : taken <;> simpa [debit, h, MState.goto, MState.adv, debited, machDebit, effOp,
      effAluRI, effAluRI3, MState.setFlags, MState.set, Function.update, Ne.symm counterReg] using encoded
  have actualWord : compare.regs 1 = boolWord value := by
    cases h : taken
    · simpa [compare, branch, start, stored, h, MState.goto, MState.adv] using debitedWord
    · simpa [compare, branch, start, stored, h, MState.goto, MState.adv,
        restoredWord reds clobber stack debit stackNe] using debitedWord
  have consume : (site.ops reds).val.drop compare.pc =
      CheckedControl.branchOps 1#u8 2#u32 3#u32 ++ (site.ops reds).val.drop 6 := rfl
  obtain ⟨branchStep, arm, branchPath, armPc⟩ := CheckedControl.source_branch
    (runtime := runtime) (layout := placement) (s := checked)
    (yesPc := 10) (noPc := 13) site.branch tested site.yesForward site.noForward consume
    (by unfold IsGpr; decide) actualWord (show LabelAt _ 2#u32 10 from rfl) (show LabelAt _ 3#u32 13 from rfl)
  obtain ⟨last, returned, lastPc, result⟩ := returnArm site value armPc
  have path := star_trans0 afterCall (star_trans0 (star_one throughLabel) (star_trans0 branchPath returned))
  refine ⟨trace, debit, stored, last, ?_, reduction, debitPc, beforeCall, storedPc, path, lastPc, result, quiet, exactTrace⟩
  change FullTrace.step runtime p placement entry = .next trace checked at checkStep
  cases value
  · change FullTrace.step runtime p placement checked =
      .next [] ((entry.charge runtime site.cost.val).2.atPc site.no) at branchStep
    simp [TracedStep.run, checkStep, branchStep, site.noReturn.compute runtime placement,
      site.noReturn.finish runtime placement, Site.word]
  · change FullTrace.step runtime p placement checked =
      .next [] ((entry.charge runtime site.cost.val).2.atPc site.yes) at branchStep
    simp [TracedStep.run, checkStep, branchStep, site.yesReturn.compute runtime placement,
      site.yesReturn.finish runtime placement, Site.word]

end BeamcProofs.Sim.SsaToMach.CheckedBlock
