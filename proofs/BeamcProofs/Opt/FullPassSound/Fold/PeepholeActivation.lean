import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceActivation

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

theorem PeepholeCoordinates.next_address (coordinates : PeepholeCoordinates run)
    {row column : Nat} {original : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (originalAt : run.original.blocks.val[row]? = some original)
    (piece : (coordinates.chunks row)[column]? = some chunk) :
    coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + column + 1) =
      coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + column) + chunk.length := by
  have before : column < original.instrs.val.length := by
    have inside := (List.getElem?_eq_some_iff.mp piece).1
    rwa [(coordinates.row originalAt).sourceWidth] at inside
  rw [Nat.add_assoc, coordinates.address originalAt before, coordinates.address originalAt before.le,
    coordinates.column_next piece, Nat.add_assoc]

theorem LinkedPeephole.initial_activation (linked : LinkedPeephole run coordinates source target external)
    {point : Point} (entry : ReferenceEntry input point)
    (process : Process World) (args : List FullVal) (stack : List Continuation) :
    ∃ h : ReplacementActivation run.replacement source target runtime
        { State.initial point process args with stack },
      h.start = point :=
  ReplacementActivation.initial linked.sourceTranslation linked.targetTranslation point entry process args stack

theorem LinkedPeephole.selected_activation (linked : LinkedPeephole run coordinates source target external)
    {state : State World} (activation : ReplacementActivation run.replacement source target runtime state)
    (selected : activation.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩) :
    ∃ process args block,
      ReferenceRun linked.original.cfg runtime source process args state.stack state ∧
      (source.blocks state.currentModule)[state.frame.point.pc]? = some block ∧
      ReferenceInstructionAt linked.original state.frame.point.pc block := by
  obtain ⟨process, args, history⟩ :=
    activation.selected_run linked.original linked.originalResolve linked.originalLink selected
  obtain ⟨block, loaded, position⟩ :=
    linked.original.instruction_location (history.functionRun.inFunction linked.original.closed)
  exact ⟨process, args, block, history, history.functionRun.inModule.symm ▸ loaded, position⟩

private theorem LinkedPeephole.source_interval (linked : LinkedPeephole run coordinates source target external) :
    run.replacement.referenceBase <
      blockPc run.original run.replacement.referenceBase run.original.blocks.val.length := by
  rw [linked.original.end_pc]
  exact linked.original.closed.1

theorem LinkedPeephole.unchanged_code (linked : LinkedPeephole run coordinates source target external)
    {state : State World} (activation : ReplacementActivation run.replacement source target runtime state)
    (different : activation.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩)
    {block : Block} (position : ReferenceInstructionAt activation.before state.frame.point.pc block) :
    (target.blocks state.currentModule)[coordinates.layout state.currentModule state.frame.point.pc]? =
      some (rewriteBlock (coordinates.layout state.currentModule) id block) :=
  activation.unchanged_code linked.source_interval linked.entries linked.closures different position

theorem LinkedPeephole.unchanged_next (linked : LinkedPeephole run coordinates source target external)
    {state : State World} (activation : ReplacementActivation run.replacement source target runtime state)
    (different : activation.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩)
    (nextInFunction : activation.before.cfg.contains (state.frame.point.pc + 1)) :
    coordinates.layout state.currentModule (state.frame.point.pc + 1) =
      coordinates.layout state.currentModule state.frame.point.pc + 1 :=
  activation.unchanged_next linked.source_interval different nextInFunction

end BeamcProofs.Opt.FullPassSound.Fold
