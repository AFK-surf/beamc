import BeamcProofs.Opt.FullPassSound.Fold.LinkedPoints

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc)
open Gvn (ActivationAgreement ActivationHistory RelatedExecution MatchedMachineResult ReferenceReplay
  empty_reference_handlers retained_exec_matches vector_index_fits)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

/-- The production Fold mask covers the row of the actual source activation. -/
def FoldLiveRows (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop :=
  ∀ (state : State World) {process : Process World} {args : List FullVal}
    (row : Usize) (block : ssa.SsaBlock) (column : Nat),
    ProgramReachable runtime source state →
    Gvn.ReachableReferenceRun lowered.code.original.cfg runtime source process args state.stack state →
    lowered.edit.original.blocks.val[row.val]? = some block →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    column ≤ block.instrs.val.length →
    useExec = false ∨ execContains final fi row true

/-- At a selected activation, the executable mask must cover the current
row and the two concrete translations must have the same relocated step. -/
structure FoldStepRules (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop where
  live : FoldLiveRows lowered runtime
  instruction : ∀ (state compared : State World) {initialProcess : Process World} {args : List FullVal}
    (row : Usize) (column : Nat)
    (block : ssa.SsaBlock) (old new : ssa.SsaInstr) (before after : Block),
    RelatedExecution lowered.linked runtime state compared →
    Gvn.ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
    state.currentModule = lowered.edit.original.mod_atom.val →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    lowered.edit.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some old →
    FoldedInstruction input.atom_table.deref final fi run.original old new →
    CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase lowered.code.original.entry.params.val
      old (CoreToFullSsa.programLink (funIndex := none) input) = some before →
    CoreToFullSsa.instr lowered.edit.updated lowered.edit.referenceBase lowered.code.original.entry.params.val
      new (CoreToFullSsa.programLink (funIndex := none) output) = some after →
    exec runtime target compared after =
      exec runtime target compared (rewriteBlock (lowered.edit.pcLayout state.currentModule) id before)
  terminator : ∀ (state compared : State World) {initialProcess : Process World} {args : List FullVal}
    (row : Usize) (old midBlk new : ssa.SsaBlock) (before after : Term),
    RelatedExecution lowered.linked runtime state compared →
    Gvn.ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
    state.currentModule = lowered.edit.original.mod_atom.val →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length →
    lowered.edit.original.blocks.val[row.val]? = some old →
    run.mid.blocks.val[row.val]? = some midBlk →
    lowered.edit.updated.blocks.val[row.val]? = some new →
    FoldedRow input.atom_table.deref fi final useExec run.definitions row run.original old midBlk →
    DomBranchChange run.mid row midBlk.term new.term →
    (useExec = false ∨ execContains final fi row true) →
    CoreToFullSsa.term lowered.edit.original lowered.edit.referenceBase lowered.code.original.entry.params.val
      (fun _ => none) old.term (CoreToFullSsa.programLink (funIndex := none) input) = some before →
    CoreToFullSsa.term lowered.edit.updated lowered.edit.referenceBase lowered.code.original.entry.params.val
      (fun _ => none) new.term (CoreToFullSsa.programLink (funIndex := none) output) = some after →
    exec runtime target compared (.control after) =
      exec runtime target compared (rewriteBlock (lowered.edit.pcLayout state.currentModule) id (.control before))

theorem LinkedFold.matched_step (lowered : LinkedFold run source target) {runtime : Runtime World}
    (rules : FoldStepRules lowered runtime) {state compared : State World}
    (related : RelatedExecution lowered.linked runtime state compared) :
    MatchedMachineResult (ActivationAgreement lowered.linked runtime)
      (step runtime source state) (step runtime target compared) := by
  obtain ⟨reachable, activation, masks, saved, relation⟩ := related
  have agreement : RelatedExecution lowered.linked runtime state compared :=
    ⟨reachable, activation, masks, saved, relation⟩
  have empty := empty_reference_handlers lowered.linked.sourceTranslation reachable
  have targetModule := relation.moduleAtom
  have targetPc : compared.frame.point.pc = lowered.edit.pcLayout state.currentModule state.frame.point.pc :=
    congrArg Point.pc relation.point
  have allLive : activation.mask = fun _ => false := by
    change lowered.linked.maskAt activation.start = _
    rw [lowered.keepsAllSlots]
  have matchCode (before after : Block)
      (read : (source.blocks state.currentModule)[state.frame.point.pc]? = some before)
      (rewritten : (target.blocks state.currentModule)[lowered.edit.pcLayout state.currentModule state.frame.point.pc]? = some after)
      (retained : lowered.edit.keepPc lowered.edit.referenceBase state.currentModule state.frame.point.pc = true)
      (same : exec runtime target compared after =
        exec runtime target compared (rewriteBlock (lowered.edit.pcLayout state.currentModule) id before)) :
      MatchedMachineResult (ActivationAgreement lowered.linked runtime)
        (step runtime source state) (step runtime target compared) := by
    have shape := Gvn.reference_code_shape lowered.linked.sourceTranslation read
    obtain ⟨_, other, coordinate⟩ := activation.location
    obtain rfl := Option.some.inj (read.symm.trans other)
    have direct := coordinate.direct_entry activation.originalLink activation.originalResolve
    have moduleAt : state.currentModule = activation.originalFunction.mod_atom.val :=
      activation.history.functionRun.inModule
    rw [← moduleAt] at direct
    rw [step, step, read, targetModule, targetPc, rewritten]
    dsimp only
    rw [same]
    refine retained_exec_matches activation reachable saved relation empty read shape direct retained id ?_
    intro operand _
    exact (relation.frame.registers.read (operand := operand) (fun slot _ => by rw [allLive])).symm
  by_cases selected : activation.start = ⟨lowered.edit.original.mod_atom.val, lowered.edit.referenceBase⟩
  · obtain ⟨_, _, walk⟩ := activation.selected_reachable_run lowered.code.original lowered.code.originalResolve
      lowered.code.originalLink selected
    have moduleAt : state.currentModule = lowered.edit.original.mod_atom.val := walk.run.functionRun.inModule
    have within := walk.run.functionRun.inFunction lowered.code.original.closed
    obtain ⟨body, read, coordinate⟩ := lowered.code.original.instruction_location within
    rw [← moduleAt] at read
    cases coordinate with
    | instruction row column block old body atRow atIns pc compiled =>
      let r : Usize := UScalar.ofNatCore row (vector_index_fits (List.getElem?_eq_some_iff.mp atRow).1)
      have rVal : r.val = row := UScalar.ofNatCore_val_eq ..
      have rowAt : lowered.edit.original.blocks.val[r.val]? = some block := by rwa [rVal]
      have stepAt : state.frame.point.pc =
          blockPc lowered.edit.original lowered.edit.referenceBase r.val + column := by rwa [rVal]
      have live := rules.live state r block column reachable walk rowAt stepAt
        (List.getElem?_eq_some_iff.mp atIns).1.le
      obtain ⟨new, before, after, rewrite, kept, sourceRead, targetRead, beforeCompile, afterCompile⟩ :=
        lowered.instructions_at rowAt atIns live
      rw [rVal, ← pc, ← moduleAt] at kept sourceRead targetRead
      exact matchCode before after sourceRead targetRead kept
        (rules.instruction state compared r column block old new before after agreement walk moduleAt
          stepAt rowAt atIns rewrite beforeCompile afterCompile)
    | terminator row block body atRow pc compiled =>
      let r : Usize := UScalar.ofNatCore row (vector_index_fits (List.getElem?_eq_some_iff.mp atRow).1)
      have rVal : r.val = row := UScalar.ofNatCore_val_eq ..
      have rowAt : lowered.edit.original.blocks.val[r.val]? = some block := by rwa [rVal]
      have stepAt : state.frame.point.pc =
          blockPc lowered.edit.original lowered.edit.referenceBase r.val + block.instrs.val.length := by
        rwa [rVal]
      have live := rules.live state r block block.instrs.val.length reachable walk rowAt stepAt (Nat.le_refl _)
      obtain ⟨new, before, after, newRow, sourceRead, targetRead, beforeCompile, afterCompile⟩ :=
        lowered.terminators_at atRow
      have targetRow : lowered.edit.updated.blocks.val[r.val]? = some new := by rwa [rVal]
      obtain ⟨midBlk, midAt, rewrite, _, _, _, domChange⟩ := lowered.folded_row rowAt targetRow
      have kept := lowered.edit.keepPc_instruction lowered.edit.referenceBase atRow (Nat.le_refl block.instrs.val.length)
      rw [ite_eq_right (Nat.lt_irrefl _), ← pc, ← moduleAt] at kept
      rw [← pc, ← moduleAt] at sourceRead targetRead
      exact matchCode (.control before) (.control after) sourceRead targetRead kept
        (rules.terminator state compared r block midBlk new before after agreement walk moduleAt stepAt rowAt midAt targetRow
          rewrite domChange live beforeCompile afterCompile)
  · obtain ⟨body, read, coordinate⟩ := activation.location
    obtain ⟨kept, rewritten⟩ := activation.unchanged_code selected coordinate
    exact matchCode body _ read rewritten kept rfl

theorem LinkedFold.replay_of_rules (lowered : LinkedFold run source target) {runtime : Runtime World}
    (rules : FoldStepRules lowered runtime) : ReferenceReplay lowered.linked runtime := by
  intro state compared related
  exact ⟨0, state, .nil state, related.1, lowered.matched_step rules related⟩

end BeamcProofs.Opt.FullPassSound.Fold
