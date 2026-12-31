import BeamcProofs.Opt.FullPassSound.Licm.LoweredProgram
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceActivation

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {runtime : Runtime World}

/-- LICM activations use the shared reference history for one edited function. -/
abbrev RoundActivation (linked : LinkedHoistRound round source target external)
    (runtime : Runtime World) (state : State World) :=
  ReplacementActivation linked.edit source target runtime state

def RoundActivation.start {linked : LinkedHoistRound round source target external} {state : State World}
    (history : RoundActivation linked runtime state) : Point :=
  ⟨history.originalFunction.mod_atom.val, history.base⟩

theorem RoundActivation.location {linked : LinkedHoistRound round source target external} {state : State World}
    (history : RoundActivation linked runtime state) :
    ∃ block, (source.blocks state.currentModule)[state.frame.point.pc]? = some block ∧
      ReferenceInstructionAt history.before state.frame.point.pc block :=
  ReplacementActivation.location history

theorem RoundActivation.initial {linked : LinkedHoistRound round source target external}
    (point : Point) (legit : ReferenceEntry p point)
    (initial : Process World) (args : List FullVal) (stack : List Continuation) :
    ∃ h : RoundActivation linked runtime { State.initial point initial args with stack },
      h.start = point :=
  ReplacementActivation.initial linked.lowerSource linked.lowerTarget point legit initial args stack

theorem RoundActivation.localStep {linked : LinkedHoistRound round source target external}
    {before after : State World} (activation : RoundActivation linked runtime before)
    (valid : before.frame.handlers = []) {trace : Trace}
    (takes : ssaLocalStep runtime source before = .next trace after) :
    ∃ following : RoundActivation linked runtime after, following.start = activation.start :=
  ReplacementActivation.localStep activation valid takes

theorem RoundActivation.resume {linked : LinkedHoistRound round source target external}
    {before callee after : State World}
    (activation : RoundActivation linked runtime before) {term : Term} {saved : Continuation}
    {values : List FullVal} {trace : Trace}
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (frame : saved.frame = before.advance.frame)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (takes : FullMachine.returnValues callee values = .next trace after) :
    ∃ resumed : RoundActivation linked runtime after, resumed.start = activation.start :=
  ReplacementActivation.resume activation read nonlocal frame continuation stack takes

private theorem placed_selected_source {edit : FunctionReplacement p q fi}
    {f g : ssa.SsaFunction} {base relocated : Nat}
    (paired : FunctionPlacement edit (f, base) (g, relocated))
    (old : ReferenceFunctionCode source f base)
    (edited : ReferenceFunctionCode source edit.original edit.referenceBase)
    (sameMod : f.mod_atom.val = edit.original.mod_atom.val)
    (sameBase : base = edit.referenceBase) : f = edit.original := by
  cases paired with
  | selected => rfl
  | otherModule different => exact False.elim (different sameMod)
  | before prior =>
    have bound : blockPc f base f.blocks.val.length ≤ base := prior.trans_eq sameBase.symm
    rw [old.end_pc] at bound
    exact False.elim ((Nat.not_lt_of_ge bound) old.closed.1)
  | after _ later =>
    have upper := Nat.not_lt_of_ge (sameBase ▸ later)
    rw [edited.end_pc] at upper
    exact False.elim (upper edited.closed.1)

/-- The selected frame carries the reference history of the actual function
being optimized, distinguished from the other functions in its module. -/
theorem RoundActivation.selected_run {linked : LinkedHoistRound round source target external}
    {state : State World} (activation : RoundActivation linked runtime state)
    (selected : activation.start = ⟨round.source.mod_atom.val, linked.edit.referenceBase⟩) :
    ∃ (initial : Process World) (args : List FullVal),
      ReferenceRun linked.original.cfg runtime source initial args state.stack state := by
  have sameMod := congrArg Point.modAtom selected
  have sameBase := congrArg Point.pc selected
  change activation.originalFunction.mod_atom.val = round.source.mod_atom.val at sameMod
  change activation.base = linked.edit.referenceBase at sameBase
  let code : ReferenceFunctionCode source linked.edit.original linked.edit.referenceBase :=
    linked.source_eq.symm ▸ linked.original
  have sameFunction : activation.originalFunction = round.source :=
    (placed_selected_source activation.paired activation.before code
      (sameMod.trans (congrArg (fun f : ssa.SsaFunction => f.mod_atom.val) linked.source_eq).symm)
      sameBase).trans linked.source_eq
  refine ⟨activation.initialProcess, activation.initialArgs, ?_⟩
  cases activation with
  | mk f g base relocated before after pair resolve resolve' link link' initial args history =>
    dsimp only at sameFunction sameBase ⊢
    subst f base
    have codeEq := ReferenceFunctionCode.eq_of_link
      (resolve.trans linked.originalResolve.symm) (link.trans linked.originalLink.symm)
    exact codeEq ▸ history

theorem LinkedHoistRound.linked_closures (linked : LinkedHoistRound round source target external)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32) :
    (CoreToFullSsa.programLink (funIndex := none) q).funs =
      (roundLayout linked.edit round.candidates.val).closures (CoreToFullSsa.programLink (funIndex := none) p).funs := by
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 :=
    fun _ found => ((Gvn.block_instruction_width found).trans_lt fits).le
  have counts := round.capture_counts (reference_term_supported linked.original) rowsFit cols
  exact reference_closures_of_preserved_counts (roundLayout linked.edit round.candidates.val)
    (fun _ _ found => linked.edit.paired_functions found)
    (fun _ found => linked.edit.no_function_lookup found) (linked.edit.linked_entry linked.relocates)
    (fun _ _ _ _ _ => by rw [counts])

theorem RoundActivation.unchanged_code {linked : LinkedHoistRound round source target external}
    {state : State World} (activation : RoundActivation linked runtime state)
    (closures : (CoreToFullSsa.programLink (funIndex := none) q).funs =
      (roundLayout linked.edit round.candidates.val).closures (CoreToFullSsa.programLink (funIndex := none) p).funs)
    (different : activation.start ≠ ⟨round.source.mod_atom.val, linked.edit.referenceBase⟩)
    {block : Block} (atPc : ReferenceInstructionAt activation.before state.frame.point.pc block) :
    (target.blocks state.currentModule)[(roundLayout linked.edit round.candidates.val) state.currentModule state.frame.point.pc]? =
        some (rewriteBlock ((roundLayout linked.edit round.candidates.val) state.currentModule) id block) := by
  have sourceInterval : linked.edit.referenceBase <
      blockPc linked.edit.original linked.edit.referenceBase linked.edit.original.blocks.val.length := by
    rw [linked.source_eq, linked.original.end_pc]
    exact linked.original.closed.1
  have unedited : activation.start ≠ ⟨linked.edit.original.mod_atom.val, linked.edit.referenceBase⟩ := by
    simpa only [linked.source_eq] using different
  exact ReplacementActivation.unchanged_code activation sourceInterval linked.relocates closures unedited atPc

/-- Calls that save a continuation in an unchanged function save the
relocation of the very next source PC. -/
theorem RoundActivation.unchanged_next {linked : LinkedHoistRound round source target external}
    {state : State World} (activation : RoundActivation linked runtime state)
    (different : activation.start ≠ ⟨round.source.mod_atom.val, linked.edit.referenceBase⟩)
    (withinNext : activation.before.cfg.contains (state.frame.point.pc + 1)) :
    roundLayout linked.edit round.candidates.val state.currentModule (state.frame.point.pc + 1) =
      roundLayout linked.edit round.candidates.val state.currentModule state.frame.point.pc + 1 := by
  have sourceInterval : linked.edit.referenceBase <
      blockPc linked.edit.original linked.edit.referenceBase linked.edit.original.blocks.val.length := by
    rw [linked.source_eq, linked.original.end_pc]
    exact linked.original.closed.1
  have unedited : activation.start ≠ ⟨linked.edit.original.mod_atom.val, linked.edit.referenceBase⟩ := by
    simpa only [linked.source_eq] using different
  exact ReplacementActivation.unchanged_next activation sourceInterval unedited withinNext

end BeamcProofs.Opt.FullPassSound.Licm
