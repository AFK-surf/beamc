import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceActivation
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceReachable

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

theorem LinkedPeephole.target_history (linked : LinkedPeephole run coordinates source target external)
    {state : State World} (reachable : ProgramReachable runtime target state)
    (moduleAt : state.currentModule = run.updated.mod_atom.val)
    (inside : run.replacement.referenceBase ≤ state.frame.point.pc ∧
      state.frame.point.pc <
        blockPc run.updated run.replacement.referenceBase run.updated.blocks.val.length) :
    ∃ initial args, ReferenceRun linked.updated.cfg runtime target initial args state.stack state := by
  have selected : output.functions.val[fi.val]? = some run.updated := by
    rw [congrArg ssa.SsaProgram.functions run.outputIs]
    exact vector_get_set (List.getElem?_eq_some_iff.mp run.originalAt).1
  exact reachable_reference_run selected linked.targetTranslation linked.external_relocation
    linked.updated linked.updatedLink linked.updatedResolve (by
      have prior := congrArg (fun program : ssa.SsaProgram => program.functions.val.take fi.val) run.outputIs
      simp only [alloc.vec.Vec.set_val_eq] at prior
      rw [List.take_set_of_le (Nat.le_refl _)] at prior
      have modEqual : run.updated.mod_atom = run.original.mod_atom := run.replacement.header.modAtom
      rw [prior, modEqual]
      rfl) reachable moduleAt inside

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

theorem LinkedPeephole.unchanged_direction (linked : LinkedPeephole run coordinates source target external)
    {state : State World} (activation : ReplacementActivation run.replacement source target runtime state)
    (different : activation.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩)
    {next : Nat} (inside : activation.before.cfg.contains next) :
    coordinates.layout state.currentModule next ≤ coordinates.layout state.currentModule state.frame.point.pc ↔
      next ≤ state.frame.point.pc := by
  have separates : activation.originalFunction.mod_atom.val ≠ run.original.mod_atom.val ∨
      activation.base ≠ run.replacement.referenceBase := by
    by_contra! equal
    apply different
    simp only [ReplacementActivation.start, equal.1, equal.2]
  have current := activation.history.functionRun.inFunction activation.before.closed
  change activation.base ≤ next ∧ next < activation.base + activation.before.compiled.size at inside
  change activation.base ≤ state.frame.point.pc ∧
    state.frame.point.pc < activation.base + activation.before.compiled.size at current
  rw [← activation.before.end_pc] at inside current
  have moduleAt : state.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  rw [moduleAt]
  change Licm.rowLayout run.replacement coordinates.column activation.originalFunction.mod_atom.val next ≤
    Licm.rowLayout run.replacement coordinates.column activation.originalFunction.mod_atom.val state.frame.point.pc ↔ _
  rw [Licm.rowLayout.unchanged run.replacement coordinates.column linked.source_interval
    activation.paired separates inside.1 inside.2,
    Licm.rowLayout.unchanged run.replacement coordinates.column linked.source_interval
    activation.paired separates current.1 current.2]
  omega

end BeamcProofs.Opt.FullPassSound.Fold
