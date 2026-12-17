import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open Spec FullMachine FullSsa Extracted
open BeamcCore.Opt
open CoreToFullSsa (blockPc slot)

/-- If this transfer crosses a static builtin import, the write is an
actual single machine step. A suspended call instead resumes its caller. An import named
`erlang:apply/2,3` is no static builtin import: `invokeExport` unwraps it first. -/
def ReferenceBuiltinTransition (runtime : Runtime World) (program : Program)
    (before after : State World) : Prop :=
  ∀ {m n : Nat} {operands : List Operand} {mode : CallMode},
    (program.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.callImport m n operands mode)) →
    runtime.isApply m n operands.length = false →
    program.exports m n operands.length = .builtin →
    ∃ trace, step runtime program before = .next trace after

def NoBuiltinImport (runtime : Runtime World) (program : Program) (term : Term) : Prop :=
  ∀ {m n : Nat} {operands : List Operand} {mode : CallMode},
    term = .callImport m n operands mode → runtime.isApply m n operands.length = false →
    program.exports m n operands.length ≠ .builtin

theorem ReferenceBuiltinTransition.no_import {runtime : Runtime World} {program : Program}
    {before after : State World} {term : Term}
    (loaded : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (excluded : NoBuiltinImport runtime program term) : ReferenceBuiltinTransition runtime program before after := by
  intro m n operands mode read notApply resolved
  have isImport := Block.control.inj (Option.some.inj (loaded.symm.trans read))
  exact (excluded isImport notApply resolved).elim

/-- Every proper prefix of a concrete activation history occurred in the
program. The current state's reachability is supplied by the machine
simulation, so a call result can extend its caller's saved history. -/
inductive ReachableReferenceRun (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (process : Process World) (args : List FullVal) (callers : List Continuation) :
    State World → Prop where
  | entry : ReachableReferenceRun cfg runtime program process args callers
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers }
  | take : ReachableReferenceRun cfg runtime program process args callers before →
      ProgramReachable runtime program before →
      ReferenceTransfer runtime program before after writes →
      ReferenceBuiltinTransition runtime program before after →
      cfg.edge before.frame.point.pc after.frame.point.pc writes →
      ReachableReferenceRun cfg runtime program process args callers after

theorem ReachableReferenceRun.run {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (history : ReachableReferenceRun cfg runtime program process args callers state) :
    ReferenceRun cfg runtime program process args callers state := by
  induction history with
  | entry => exact .entry
  | take _ _ transfer _ edge ih => exact ih.take transfer edge

theorem ReachableReferenceRun.take_local {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after : State World} {trace : Trace}
    (code : ReferenceFunctionCode program f base)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (reachable : ProgramReachable runtime program before)
    (noHandlers : before.frame.handlers = [])
    (takes : ssaLocalStep runtime program before = .next trace after) :
    ReachableReferenceRun code.cfg runtime program initial args callers after := by
  obtain ⟨writes, transfer, edge⟩ := history.run.local_transfer code noHandlers takes
  exact history.take reachable transfer (fun _ _ _ => ⟨_, (scopedStep_next.mp takes).1⟩) edge

theorem ReachableReferenceRun.resume_call {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after callee : State World} {trace : Trace} {saved : Continuation}
    {term : Term} {values : List FullVal}
    (code : ReferenceFunctionCode program f base)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (reachable : ProgramReachable runtime program before)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (observed : ReferenceBuiltinTransition runtime program before after)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (returned : returnValues callee values = .next trace after) :
    ReachableReferenceRun code.cfg runtime program initial args callers after := by
  obtain ⟨writes, transfer, edge⟩ :=
    history.run.return_transfer code lookup nonlocal continuation stack frame returned
  exact history.take reachable transfer observed edge

/-- For a dominated instruction result, check the register at the actual
last defining transfer and use the verifier to exclude intervening writes. -/
theorem ReachableReferenceRun.instruction_result {program : Program} {f : ssa.SsaFunction}
    {base row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {id : ssa.ValId}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (code : ReferenceFunctionCode program f base)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[column]? = some instruction)
    (defines : id ∈ verifierDestinations instruction)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers state)
    (inScope : ReferenceValueInScope code id state.frame.point.pc)
    (accept : Option FullVal → Prop)
    (validWrite : ∀ {before after : State World},
      ProgramReachable runtime program before → before.currentModule = f.mod_atom.val →
      before.frame.point.pc = blockPc f base row + column →
      ReferenceBuiltinTransition runtime program before after →
      accept (after.frame.regs (slot code.entry.params.val id))) :
    accept (state.frame.regs (slot code.entry.params.val id)) := by
  let continuation := blockPc f base row + (column + 1)
  have site : ReferenceWriteSite f base id continuation :=
    ReferenceWriteSite.instruction rowAt atInstruction defines
  have aboveEntry : base < continuation :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨writer, written, dominates⟩ := inScope
  rw [written.unique (verified_unique_destinations verified fits) site] at dominates
  have permanent : PathAvoids (CfgSuccessor code.cfg) continuation base state.frame.point.pc → False :=
    dominates.elim (fun atEntry => (Nat.ne_of_gt aboveEntry atEntry).elim) (fun impossible => impossible)
  clear dominates
  induction history with
  | entry => exact (permanent .refl).elim
  | @take before after writes prior reachable transfer observed edge ih =>
    have previous := prior.run.functionRun.inFunction code.closed
    by_cases definedNow : after.frame.point.pc = continuation
    · have exactEdge : code.cfg.edge before.frame.point.pc (blockPc f base row + (column + 1)) writes :=
        by simpa only [definedNow] using edge
      have executed := code.instruction_predecessor rowAt (List.getElem?_eq_some_iff.mp atInstruction).1
        previous exactEdge
      exact validWrite reachable prior.run.functionRun.inModule executed observed
    · have unchanged := transfer.registers.registers.unchanged (slot code.entry.params.val id) (fun write =>
        definedNow (code.write_only_at verified fits site previous edge write))
      rw [unchanged]
      exact ih (fun route => permanent (route.tail ⟨⟨writes, edge⟩, definedNow⟩))

end BeamcProofs.Opt.FullPassSound.Gvn
