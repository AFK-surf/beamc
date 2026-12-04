import BeamcProofs.Sim.EndToEnd.ChargedSelection
import BeamcProofs.Sim.EndToEnd.ExampleOps
import BeamcProofs.Sim.SsaToMach.CheckedControl

/-!
Reference instruction selection for a checked FullSsa return region. Constants
and additions of known integer operands materialize their result as a word.
The compiler may attach a budget check to that group. This file describes a
Lean lowering rule, independent of the extracted production lower_rt.
-/

namespace BeamcProofs.Sim.SsaToMach.CheckedReturn

open Aeneas.Std beamc_core
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.EndToEnd
open Opt.FullPassSound (MachOpSelection)

inductive IntExpr where
  | constSmall (value : Int)
  | add (left right : Int)

def IntExpr.value : IntExpr → Int
  | .constSmall value => value
  | .add left right => left + right

def IntExpr.block (expr : IntExpr) (slot : Nat) : FullSsa.PrimBlock :=
  match expr with
  | .constSmall value => ⟨.move, [.constant (.int value)], [slot], none⟩
  | .add left right => ⟨.add, [.constant (.int left), .constant (.int right)], [slot], none⟩

def writeResult (entry : FullMachine.State World) (slot : Nat) (n : Int) : FullMachine.State World :=
  (entry.withRegs (entry.frame.regs.write slot (.int n))).advance

/-- Read the two operations from the program produced by the optimizer.
The emitted word must represent the integer that these operations return. -/
structure Site (p : FullSsa.Program) (entry : FullMachine.State World) where
  expr : IntExpr
  slot : Nat
  fits : -(2 ^ 63 : Int) ≤ expr.value ∧ expr.value < 2 ^ 63
  body : (p.blocks entry.currentModule)[entry.frame.point.pc]? = some (.prim (expr.block slot))
  terminal :
    (p.blocks entry.currentModule)[entry.frame.point.pc + 1]? = some (.control (.ret (.param (slot + 1)))) ∨
    (p.blocks entry.currentModule)[entry.frame.point.pc + 1]? = some (.control (.retMany [.param (slot + 1)]))
  outermost : entry.stack = []

def Site.word {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry) : U64 :=
  ⟨BitVec.ofInt 64 site.expr.value⟩

theorem Site.encoded {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry) :
    site.word.bv.toInt = site.expr.value :=
  BitVec.toInt_ofInt_eq_self (by decide) site.fits.1 site.fits.2

def Site.after {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry) : FullMachine.State World :=
  writeResult entry site.slot site.expr.value

theorem Site.compute {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry)
    (runtime : Runtime World) (placement : FullTrace.Placement) :
    FullTrace.step runtime p placement entry = .next [] site.after := by
  rw [FullTrace.step_correct]
  change (match (p.blocks entry.currentModule)[entry.frame.point.pc]? with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime p entry block) = _
  rw [site.body]
  unfold Site.after
  cases site.expr <;> rfl

theorem Site.finish {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry)
    (runtime : Runtime World) (placement : FullTrace.Placement) :
    FullTrace.step runtime p placement site.after =
      .done [.evReturn (.int site.word.bv.toInt)] (.returned (.int site.word.bv.toInt)) := by
  rw [FullTrace.step_correct, site.encoded]
  change (match (p.blocks entry.currentModule)[entry.frame.point.pc + 1]? with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime p site.after block) = _
  rcases site.terminal with read | read
  all_goals
    rw [read]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullMachine.returnValue,
      FullMachine.returnValues, Site.after, writeResult, FullMachine.State.advance, FullMachine.State.atPc, FullMachine.State.withRegs,
      FullMachine.RegFile.write, site.outermost]

/-- A constant result is materialized in the ABI result register. The check
uses the architecture's pinned counter, with a separate cold branch target. -/
def returnOps (reg : U8) (word : U64) : Slice mach.MachOp :=
  Slice.from ([.MovRI 0#u8 word] ++ CheckedControl.reductionOps reg 1#i32 0#u32 ++
    [.Jmp 0#u32, .Label 0#u32]) (by change 5 ≤ Usize.max; scalar_tac)

def Site.ops {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry) (reg : U8) :
    Slice mach.MachOp := returnOps reg site.word

def entryCPU (reg : U8) : MState := exampleMachine.set reg.val 2
def valueCPU (reg : U8) (word : U64) : MState := ((entryCPU reg).set 0 word.bv).adv
def returnCPU (reg : U8) (word : U64) : MState := (machDebit reg 1#i32 (valueCPU reg word)).adv

def atEntry (m : MState) : Prop := m.pc = 0 ∧ m.regs 0 = 0
def atReturn (word : U64) (m : MState) : Prop := m.pc = 3 ∧ m.regs 0 = word.bv

theorem before {reg : U8} (nonzero : reg.val ≠ 0) : atEntry (entryCPU reg) := by
  exact ⟨rfl, by simp [entryCPU, exampleMachine, MState.set, Function.update, Ne.symm nonzero]⟩

theorem returned {reg : U8} (word : U64) (nonzero : reg.val ≠ 0) : atReturn word (returnCPU reg word) := by
  exact ⟨rfl, by simp [returnCPU, valueCPU, machDebit, effOp, effAluRI, effAluRI3, MState.setFlags,
    MState.adv, MState.set, Function.update, Ne.symm nonzero]⟩

private theorem move (reg : U8) (word : U64) :
    (Sim.machLTS (returnOps reg word).val).step (entryCPU reg) none (valueCPU reg word) :=
  ⟨rfl, .movRI (d := 0#u8) (imm := word) rfl (by unfold IsGpr; decide)⟩

private theorem debit {reg : U8} (word : U64) (nonzero : reg.val ≠ 0) :
    MachReduction (returnOps reg word).val reg 1#i32 (valueCPU reg word) false (returnCPU reg word) := by
  have cold : LabelAt (returnOps reg word).val 0#u32 4 := rfl
  apply CheckedControl.reduction (rest := [.Jmp 0#u32, .Label 0#u32]) (taken := false) rfl cold
    (by decide) (by decide)
  have counter : (valueCPU reg word).regs reg.val = 2 := by
    simp [valueCPU, entryCPU, MState.adv, MState.set, Function.update, nonzero]
  change cmpCond .Le ((valueCPU reg word).regs reg.val) ((1#i32).bv.signExtend 64) = some false
  rw [counter]
  rfl

private theorem run {reg : U8} (word : U64) (tracked : IsGpr reg) (nonzero : reg.val ≠ 0) :
    Mach.Star (Sim.machLTS (returnOps reg word).val) (entryCPU reg) [] (returnCPU reg word) := by
  have sub : (Sim.machLTS (returnOps reg word).val).step (valueCPU reg word) none
      (machDebit reg 1#i32 (valueCPU reg word)) := ⟨rfl, .aluRI (op := .Sub) rfl tracked⟩
  have branch : (Sim.machLTS (returnOps reg word).val).step (machDebit reg 1#i32 (valueCPU reg word)) none
      (returnCPU reg word) :=
    ⟨rfl, .jccNot (c := .Le) (l := 0#u32) rfl (debit word nonzero).condition⟩
  exact .step (move reg word) (.step sub (.step branch (.refl _)))

/-- Source steps are obtained from the checked reads. The sole selected
group includes an inserted budget check and selects its continuing edge. -/
def Site.selection {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry)
    (runtime : Runtime World) (placement : FullTrace.Placement)
    (reg : U8) (tracked : IsGpr reg) (nonzero : reg.val ≠ 0) :
    MachOpSelection (site.ops reg).val runtime (FullTrace.step runtime p placement) where
  represents s m := (s = entry ∧ atEntry m.1) ∨ (s = site.after ∧ atReturn site.word m.1)
  group m trace n := m.1 = entryCPU reg ∧ n.1 = returnCPU reg site.word ∧ trace = [] ∧ m.2 = n.2
  stops m trace final := atReturn site.word m.1 ∧
    trace = [.evReturn (.int site.word.bv.toInt)] ∧ final = .returned (.int site.word.bv.toInt)
  groupPath m _ n group := by
    obtain ⟨first, last, rfl, world⟩ := group
    exact ⟨rfl, world, first.symm ▸ last.symm ▸ run site.word tracked nonzero⟩
  stopFinal _ _ _ stopped := by
    obtain ⟨_, rfl, rfl⟩ := stopped
    exact .inl ⟨_, rfl, rfl⟩
  step _ _ _ _ related group := by
    obtain ⟨first, last, rfl, _⟩ := group
    rcases related with ⟨rfl, _⟩ | ⟨_, ready⟩
    · exact ⟨site.after, [], site.compute runtime placement, .inr ⟨rfl, last.symm ▸ returned _ nonzero⟩, rfl⟩
    · rw [first] at ready
      exact ((by decide : (0 : Nat) ≠ 3) ready.1).elim
  finish _ _ _ _ related stopped := by
    obtain ⟨ready, rfl, rfl⟩ := stopped
    rcases related with ⟨_, initial⟩ | ⟨rfl, _⟩
    · exact ((by decide : (0 : Nat) ≠ 3) (initial.1.symm.trans ready.1)).elim
    · exact ⟨_, site.finish runtime placement, rfl⟩

def Site.groups {p : FullSsa.Program} {entry : FullMachine.State World} (site : Site p entry)
    (runtime : Runtime World) (placement : FullTrace.Placement)
    (reg : U8) (tracked : IsGpr reg) (nonzero : reg.val ≠ 0) :
    MachReductionGroups (site.selection runtime placement reg tracked nonzero) reg where
  index := 1
  cost := 1#i32
  positive := by decide
  split := by
    intro m n _ _ _ group
    have first : m = entryCPU reg := group.1
    have last : n = returnCPU reg site.word := group.2.1
    refine ⟨valueCPU reg site.word, ?_, ?_⟩
    · rw [first]
      exact star_one (move reg site.word)
    · rw [last]
      exact .check rfl (debit site.word nonzero)

end BeamcProofs.Sim.SsaToMach.CheckedReturn
