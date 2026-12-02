import BeamcProofs.Opt.FullPassSound.Licm.LoweredProgram
import BeamcProofs.Opt.FullPassSound.Gvn.ActivationHistory

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {runtime : Runtime World}

/-- A concrete activation carries the exact code slices of its entry
and the original reference execution up to its current instruction. -/
structure RoundActivation (linked : LinkedHoistRound round source target external)
    (runtime : Runtime World) (state : State World) where
  originalFunction : ssa.SsaFunction
  optimizedFunction : ssa.SsaFunction
  base : Nat
  relocated : Nat
  before : ReferenceFunctionCode source originalFunction base
  after : ReferenceFunctionCode target optimizedFunction relocated
  paired : FunctionPlacement linked.edit (originalFunction, base) (optimizedFunction, relocated)
  originalResolve : before.resolve = fun _ => none
  optimizedResolve : after.resolve = fun _ => none
  originalLink : before.link = CoreToFullSsa.programLink p
  optimizedLink : after.link = CoreToFullSsa.programLink q
  initialProcess : Process World
  initialArgs : List FullVal
  history : ReferenceRun before.cfg runtime source initialProcess initialArgs state.stack state

def RoundActivation.start {linked : LinkedHoistRound round source target external} {state : State World}
    (history : RoundActivation linked runtime state) : Point :=
  ⟨history.originalFunction.mod_atom.val, history.base⟩

theorem RoundActivation.location {linked : LinkedHoistRound round source target external} {state : State World}
    (history : RoundActivation linked runtime state) :
    ∃ block, (source.blocks state.currentModule)[state.frame.point.pc]? = some block ∧
      ReferenceInstructionAt history.before state.frame.point.pc block := by
  have moduleAt : state.currentModule = history.originalFunction.mod_atom.val := history.history.functionRun.inModule
  rw [moduleAt]
  exact history.before.instruction_location (history.history.functionRun.inFunction history.before.closed)

theorem RoundActivation.initial {linked : LinkedHoistRound round source target external}
    (point : Point) (legit : ReferenceEntry p point)
    (initial : Process World) (args : List FullVal) (stack : List Continuation) :
    ∃ h : RoundActivation linked runtime { State.initial point initial args with stack },
      h.start = point := by
  obtain ⟨f, g, relocated, before, after, inModule, paired, sourceResolve, sourceLink,
    targetResolve, targetLink⟩ := reference_entry_pair_of_replacement linked.edit linked.lowerSource linked.lowerTarget legit
  cases point with
  | mk m pc =>
    dsimp only at inModule
    subst m
    exact ⟨⟨f, g, pc, relocated, before, after, paired, sourceResolve, targetResolve,
      sourceLink, targetLink, initial, args, .entry⟩, rfl⟩


theorem RoundActivation.localStep {linked : LinkedHoistRound round source target external}
    {before after : State World} (activation : RoundActivation linked runtime before)
    (valid : before.frame.handlers = []) {trace : Trace}
    (takes : ssaLocalStep runtime source before = .next trace after) :
    ∃ following : RoundActivation linked runtime after, following.start = activation.start := by
  have stack := (scopedStep_next.mp takes).2.2.1
  refine ⟨{
    originalFunction := activation.originalFunction
    optimizedFunction := activation.optimizedFunction
    base := activation.base
    relocated := activation.relocated
    before := activation.before
    after := activation.after
    paired := activation.paired
    originalResolve := activation.originalResolve
    optimizedResolve := activation.optimizedResolve
    originalLink := activation.originalLink
    optimizedLink := activation.optimizedLink
    initialProcess := activation.initialProcess
    initialArgs := activation.initialArgs
    history := stack ▸ activation.history.take_local activation.before valid takes }, rfl⟩

theorem RoundActivation.resume {linked : LinkedHoistRound round source target external}
    {before callee after : State World}
    (activation : RoundActivation linked runtime before) {term : Term} {saved : Continuation}
    {values : List FullVal} {trace : Trace}
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (frame : saved.frame = before.advance.frame)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (takes : FullMachine.returnValues callee values = .next trace after) :
    ∃ resumed : RoundActivation linked runtime after, resumed.start = activation.start := by
  have restored := (returnValues_register_effect callee values stack takes).2.1
  refine ⟨{
    originalFunction := activation.originalFunction
    optimizedFunction := activation.optimizedFunction
    base := activation.base
    relocated := activation.relocated
    before := activation.before
    after := activation.after
    paired := activation.paired
    originalResolve := activation.originalResolve
    optimizedResolve := activation.optimizedResolve
    originalLink := activation.originalLink
    optimizedLink := activation.optimizedLink
    initialProcess := activation.initialProcess
    initialArgs := activation.initialArgs
    history := restored.symm ▸ activation.history.resume_call activation.before read continuation stack frame takes
  }, rfl⟩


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

private theorem placed_unchanged {edit : FunctionReplacement p q fi}
    {f g : ssa.SsaFunction} {base relocated : Nat}
    (paired : FunctionPlacement edit (f, base) (g, relocated))
    (separates : f.mod_atom.val ≠ edit.original.mod_atom.val ∨ base ≠ edit.referenceBase) :
    g = f := by
  cases paired with
  | selected => exact False.elim (separates.elim (fun h => h rfl) (fun h => h rfl))
  | otherModule | before | after => rfl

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
    (CoreToFullSsa.programLink q).funs =
      (roundLayout linked.edit round.candidates.val).closures (CoreToFullSsa.programLink p).funs := by
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 :=
    fun _ found => ((Gvn.block_instruction_width found).trans_lt fits).le
  have counts := round.capture_counts (reference_term_supported linked.original) rowsFit cols
  exact reference_closures_of_preserved_counts (roundLayout linked.edit round.candidates.val)
    (fun _ _ found => linked.edit.paired_functions found)
    (fun _ found => linked.edit.no_function_lookup found) (linked.edit.linked_entry linked.relocates)
    (fun _ _ _ _ _ => by rw [counts])

theorem RoundActivation.unchanged_code {linked : LinkedHoistRound round source target external}
    {state : State World} (activation : RoundActivation linked runtime state)
    (closures : (CoreToFullSsa.programLink q).funs =
      (roundLayout linked.edit round.candidates.val).closures (CoreToFullSsa.programLink p).funs)
    (different : activation.start ≠ ⟨round.source.mod_atom.val, linked.edit.referenceBase⟩)
    {block : Block} (atPc : ReferenceInstructionAt activation.before state.frame.point.pc block) :
    (target.blocks state.currentModule)[(roundLayout linked.edit round.candidates.val) state.currentModule state.frame.point.pc]? =
        some (rewriteBlock ((roundLayout linked.edit round.candidates.val) state.currentModule) id block) := by
  have separates : activation.originalFunction.mod_atom.val ≠ linked.edit.original.mod_atom.val ∨
      activation.base ≠ linked.edit.referenceBase := by
    by_contra! equal
    apply different
    simp only [RoundActivation.start, equal.1, equal.2, linked.source_eq]
  have inside := activation.history.functionRun.inFunction activation.before.closed
  change activation.base ≤ state.frame.point.pc ∧
    state.frame.point.pc < activation.base + activation.before.compiled.size at inside
  have current : state.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  have bound := inside.2
  rw [← activation.before.end_pc] at bound
  have sourceInterval : linked.edit.referenceBase <
      blockPc linked.edit.original linked.edit.referenceBase linked.edit.original.blocks.val.length := by
    rw [linked.source_eq, linked.original.end_pc]
    exact linked.original.closed.1
  have moved := roundLayout.unchanged linked.edit round.candidates.val sourceInterval
    activation.paired separates inside.1 bound
  have unchanged := placed_unchanged activation.paired separates
  have entry : activation.after.entry = activation.before.entry := by
    apply Option.some.inj
    rw [← activation.after.entryRead, ← activation.before.entryRead, unchanged]
  have linkedCode : ReferenceRelocation (roundLayout linked.edit round.candidates.val) activation.originalFunction
      activation.optimizedFunction activation.base activation.relocated activation.before.link
      activation.after.link := by
    rw [activation.originalLink, activation.optimizedLink]
    refine ⟨(FunctionPlacement.header activation.paired).modAtom, ?_, ?_,
      ?_, linked.edit.linked_callee linked.relocates,
      linked.edit.linked_export_ids, ?_, linked.edit.linked_literals⟩
    · rw [unchanged]
    · intro row
      rw [unchanged]
    · intro row valid
      have start : activation.base ≤ blockPc activation.originalFunction activation.base row := by
        rw [reference_blockPc_add_base]
        exact Nat.le_add_right _ _
      obtain ⟨physical, found⟩ := show ∃ block, activation.originalFunction.blocks.val[row]? = some block
        from ⟨_, List.getElem?_eq_getElem valid⟩
      have last : blockPc activation.originalFunction activation.base row <
          blockPc activation.originalFunction activation.base activation.originalFunction.blocks.val.length := by
        rw [RowCompaction.blockPc_rowOffset, RowCompaction.blockPc_rowOffset]
        have within := offset_in_rows found (col := 0) (Nat.zero_le _)
        omega
      change blockPc activation.optimizedFunction activation.relocated row =
        roundLayout linked.edit round.candidates.val activation.originalFunction.mod_atom.val
          (blockPc activation.originalFunction activation.base row)
      rw [roundLayout.unchanged linked.edit round.candidates.val sourceInterval activation.paired separates start last,
        reference_blockPc_add_base activation.optimizedFunction activation.relocated,
        reference_blockPc_add_base activation.originalFunction activation.base, unchanged, Nat.add_sub_cancel_left]
    · rw [closures]
      exact (roundLayout linked.edit round.candidates.val).closure_signatures _
  rw [current, moved]
  have modEqual : activation.optimizedFunction.mod_atom.val = activation.originalFunction.mod_atom.val :=
    congrArg (fun (f : ssa.SsaFunction) => f.mod_atom.val) unchanged
  cases atPc with
  | instruction row column b inst actual rowAt columnAt sourceAt lowered =>
    have rowAtTarget : activation.optimizedFunction.blocks.val[row]? = some b := unchanged.symm ▸ rowAt
    obtain ⟨actual', placed, decoded⟩ := activation.after.instruction_at rowAtTarget columnAt
    have rowShift : blockPc activation.optimizedFunction activation.relocated row =
        activation.relocated + (blockPc activation.originalFunction activation.base row - activation.base) := by
      rw [reference_blockPc_add_base activation.optimizedFunction activation.relocated,
        reference_blockPc_add_base activation.originalFunction activation.base, unchanged, Nat.add_sub_cancel_left]
    have starts : activation.base ≤ blockPc activation.originalFunction activation.base row := by
      rw [reference_blockPc_add_base]
      exact Nat.le_add_right _ _
    have mapPc : activation.relocated + (state.frame.point.pc - activation.base) =
        blockPc activation.optimizedFunction activation.relocated row + column := by
      rw [rowShift, sourceAt]
      omega
    rw [modEqual] at placed
    rw [mapPc, placed]
    have equality := linkedCode.instruction activation.before.entry.params.val inst
    rw [lowered, Option.map_some, ← entry, decoded] at equality
    exact equality
  | terminator row b term rowAt sourceAt lowered =>
    have rowAtTarget : activation.optimizedFunction.blocks.val[row]? = some b := unchanged.symm ▸ rowAt
    obtain ⟨term', placed, decoded⟩ := activation.after.terminator_at rowAtTarget
    have rowShift : blockPc activation.optimizedFunction activation.relocated row =
        activation.relocated + (blockPc activation.originalFunction activation.base row - activation.base) := by
      rw [reference_blockPc_add_base activation.optimizedFunction activation.relocated,
        reference_blockPc_add_base activation.originalFunction activation.base, unchanged, Nat.add_sub_cancel_left]
    have starts : activation.base ≤ blockPc activation.originalFunction activation.base row := by
      rw [reference_blockPc_add_base]
      exact Nat.le_add_right _ _
    have mapPc : activation.relocated + (state.frame.point.pc - activation.base) =
        blockPc activation.optimizedFunction activation.relocated row + b.instrs.val.length := by
      rw [rowShift, sourceAt]
      omega
    rw [modEqual] at placed
    rw [mapPc, placed]
    have equality := linkedCode.terminator activation.before.entry.params.val b.term
    rw [activation.originalResolve] at lowered
    rw [activation.optimizedResolve] at decoded
    rw [lowered, Option.map_some, Option.map_some, ← entry, decoded, Option.map_some] at equality
    exact equality

/-- Calls that save a continuation in an unchanged function save the
relocation of the very next source PC. -/
theorem RoundActivation.unchanged_next {linked : LinkedHoistRound round source target external}
    {state : State World} (activation : RoundActivation linked runtime state)
    (different : activation.start ≠ ⟨round.source.mod_atom.val, linked.edit.referenceBase⟩)
    (withinNext : activation.before.cfg.contains (state.frame.point.pc + 1)) :
    roundLayout linked.edit round.candidates.val state.currentModule (state.frame.point.pc + 1) =
      roundLayout linked.edit round.candidates.val state.currentModule state.frame.point.pc + 1 := by
  have separates : activation.originalFunction.mod_atom.val ≠ linked.edit.original.mod_atom.val ∨
      activation.base ≠ linked.edit.referenceBase := by
    by_contra! equal
    apply different
    simp only [RoundActivation.start, equal.1, equal.2, linked.source_eq]
  have sourceInterval : linked.edit.referenceBase <
      blockPc linked.edit.original linked.edit.referenceBase linked.edit.original.blocks.val.length := by
    rw [linked.source_eq, linked.original.end_pc]
    exact linked.original.closed.1
  have within := activation.history.functionRun.inFunction activation.before.closed
  change activation.base ≤ state.frame.point.pc ∧
    state.frame.point.pc < activation.base + activation.before.compiled.size at within
  change activation.base ≤ state.frame.point.pc + 1 ∧
    state.frame.point.pc + 1 < activation.base + activation.before.compiled.size at withinNext
  rw [← activation.before.end_pc] at within withinNext
  have moduleAt : state.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  rw [moduleAt]
  rw [roundLayout.unchanged linked.edit round.candidates.val sourceInterval activation.paired separates within.1 within.2,
    roundLayout.unchanged linked.edit round.candidates.val sourceInterval activation.paired separates withinNext.1 withinNext.2]
  omega

end BeamcProofs.Opt.FullPassSound.Licm
