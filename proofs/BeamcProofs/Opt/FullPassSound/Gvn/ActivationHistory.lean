import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement
import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates
import BeamcProofs.Opt.FullPassSound.Gvn.ReachableHistory
import BeamcProofs.Opt.FullPassSound.Gvn.DomBranchSound

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc)
open Compaction (blockOperands)

variable {input optimized : ssa.SsaProgram} {index : Usize} {removed : U32}
  {run : GvnExecution input optimized index removed}
  {source target : Program} {runtime : Runtime World}

structure LinkedGvn (run : GvnExecution input optimized index removed) (source target : Program) where
  external : Exports
  sourceTranslation : CoreToFullSsa.program (funIndex := none) input external = some source
  targetTranslation : CoreToFullSsa.program (funIndex := none) optimized (run.pcLayout.exports external) = some target
  externalEntries : ReferenceExternalEntries input external
  selected : SelectedReferenceCode run source target

/-- GVN removes registers only in the edited activation.
Saved frames keep the mask of their caller's entry point. -/
noncomputable def LinkedGvn.maskAt (linked : LinkedGvn run source target) (point : Point) :
    Nat → Bool :=
  if point = ⟨run.original.mod_atom.val, run.referenceBase⟩ then
    deletedSlot run.original run.marks linked.selected.original.entry.params.val
  else fun _ => false

/-- The same reference linker and call stack machinery is used by each
function edit. A pass supplies only its per-entry register mask. -/
structure LinkedReference (edit : FunctionEdit input optimized index) (source target : Program) where
  external : Exports
  sourceTranslation : CoreToFullSsa.program (funIndex := none) input external = some source
  targetTranslation : CoreToFullSsa.program (funIndex := none) optimized (edit.pcLayout.exports external) = some target
  externalEntries : ReferenceExternalEntries input external
  closureRelocation : (CoreToFullSsa.programLink (funIndex := none) optimized).funs =
    edit.pcLayout.closures (CoreToFullSsa.programLink (funIndex := none) input).funs
  maskAt : Point → Nat → Bool

noncomputable def LinkedGvn.reference (linked : LinkedGvn run source target) :
    LinkedReference run.functionEdit source target :=
  ⟨linked.external, linked.sourceTranslation, linked.targetTranslation, linked.externalEntries,
    run.linked_closures, linked.maskAt⟩

variable {edit : FunctionEdit input optimized index}

/-- A concrete activation carries the exact code slices of its entry
and the original reference execution up to its current instruction. -/
structure ActivationHistory (linked : LinkedReference edit source target)
    (runtime : Runtime World) (state : State World) where
  originalFunction : ssa.SsaFunction
  optimizedFunction : ssa.SsaFunction
  base : Nat
  relocated : Nat
  before : ReferenceFunctionCode source originalFunction base
  after : ReferenceFunctionCode target optimizedFunction relocated
  paired : FunctionPlacement edit.replacement (originalFunction, base) (optimizedFunction, relocated)
  originalResolve : before.resolve = fun _ => none
  optimizedResolve : after.resolve = fun _ => none
  originalLink : before.link = CoreToFullSsa.programLink (funIndex := none) input
  optimizedLink : after.link = CoreToFullSsa.programLink (funIndex := none) optimized
  initialProcess : Process World
  initialArgs : List FullVal
  reachableHistory : ReachableReferenceRun before.cfg runtime source initialProcess initialArgs state.stack state

theorem ActivationHistory.history {edit : FunctionEdit input optimized index} {linked : LinkedReference edit source target} {state : State World}
    (activation : ActivationHistory linked runtime state) :
    ReferenceRun activation.before.cfg runtime source activation.initialProcess activation.initialArgs
      state.stack state := activation.reachableHistory.run

def ActivationHistory.start {linked : LinkedReference edit source target} {state : State World}
    (history : ActivationHistory linked runtime state) : Point :=
  ⟨history.originalFunction.mod_atom.val, history.base⟩

noncomputable def ActivationHistory.mask {linked : LinkedReference edit source target} {state : State World}
    (history : ActivationHistory linked runtime state) : Nat → Bool :=
  linked.maskAt history.start

theorem ActivationHistory.location {linked : LinkedReference edit source target} {state : State World}
    (history : ActivationHistory linked runtime state) :
    ∃ block, (source.blocks state.currentModule)[state.frame.point.pc]? = some block ∧
      ReferenceInstructionAt history.before state.frame.point.pc block := by
  have moduleAt : state.currentModule = history.originalFunction.mod_atom.val := history.history.functionRun.inModule
  rw [moduleAt]
  exact history.before.instruction_location (history.history.functionRun.inFunction history.before.closed)

theorem ActivationHistory.initial {linked : LinkedReference edit source target}
    (point : Point) (legit : ReferenceEntry input point)
    (initial : Process World) (args : List FullVal) (stack : List Continuation) :
    ∃ h : ActivationHistory linked runtime { State.initial point initial args with stack },
      h.start = point := by
  obtain ⟨f, g, relocated, before, after, inModule, paired, sourceResolve, sourceLink,
    targetResolve, targetLink⟩ := reference_entry_pair_of_edit edit linked.sourceTranslation linked.targetTranslation legit
  cases point with
  | mk m pc =>
    dsimp only at inModule
    subst m
    exact ⟨⟨f, g, pc, relocated, before, after, paired, sourceResolve, targetResolve,
      sourceLink, targetLink, initial, args, .entry⟩, rfl⟩

/-- Each physical continuation keeps the reference state immediately
before its call. The resumption follows that call's actual CFG edge. -/
inductive CallerHistory (linked : LinkedReference edit source target) (runtime : Runtime World) :
    List (Nat → Bool) → List Continuation → Prop where
  | nil : CallerHistory linked runtime [] []
  | cons {before : State World} {caller : Continuation} {masks : List (Nat → Bool)} {term : Term}
      (activation : ActivationHistory linked runtime before)
      (reachable : ProgramReachable runtime source before)
      (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
      (nonlocal : ssaLocalBlock (.control term) = false)
      (notBuiltin : NoBuiltinImport runtime source term)
      (frame : caller.frame = before.advance.frame)
      (continuation : (before.frame.point.pc + 1, caller.workerDsts.getD [caller.dst]) ∈
        controlSuccessors before.frame.point.pc [] term)
      (earlier : CallerHistory linked runtime masks before.stack) :
      CallerHistory linked runtime (activation.mask :: masks) (caller :: before.stack)

/-- The relational invariant retains a real reference history for every
source activation and every suspended caller. -/
def ActivationAgreement (linked : LinkedReference edit source target) (runtime : Runtime World)
    (a b : State World) : Prop :=
  ∃ (activation : ActivationHistory linked runtime a) (masks : List (Nat → Bool)),
    CallerHistory linked runtime masks a.stack ∧
      StateAgreement edit.pcLayout activation.mask masks a b

def RelatedExecution (linked : LinkedReference edit source target) (runtime : Runtime World)
    (a b : State World) : Prop :=
  ProgramReachable runtime source a ∧ ActivationAgreement linked runtime a b

theorem ActivationHistory.localStep {linked : LinkedReference edit source target} {before after : State World}
    (history : ActivationHistory linked runtime before) (reachable : ProgramReachable runtime source before)
    (valid : before.frame.handlers = [])
    {trace : Trace} (takes : ssaLocalStep runtime source before = .next trace after) :
    ∃ continuation : ActivationHistory linked runtime after, continuation.mask = history.mask := by
  have stack := (scopedStep_next.mp takes).2.2.1
  refine ⟨{
    originalFunction := history.originalFunction
    optimizedFunction := history.optimizedFunction
    base := history.base
    relocated := history.relocated
    before := history.before
    after := history.after
    paired := history.paired
    originalResolve := history.originalResolve
    optimizedResolve := history.optimizedResolve
    originalLink := history.originalLink
    optimizedLink := history.optimizedLink
    initialProcess := history.initialProcess
    initialArgs := history.initialArgs
    reachableHistory := stack ▸ history.reachableHistory.take_local history.before reachable valid takes }, rfl⟩

theorem ActivationHistory.unchanged_code {linked : LinkedReference edit source target}
    {state : State World} (activation : ActivationHistory linked runtime state)
    (different : activation.start ≠ ⟨edit.original.mod_atom.val, edit.referenceBase⟩)
    {block : Block} (atPc : ReferenceInstructionAt activation.before state.frame.point.pc block) :
    edit.keepPc edit.referenceBase state.currentModule state.frame.point.pc = true ∧
      (target.blocks state.currentModule)[edit.pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock (edit.pcLayout state.currentModule) id block) := by
  have separates : activation.originalFunction.mod_atom.val ≠ edit.original.mod_atom.val ∨
      activation.base ≠ edit.referenceBase := by
    by_contra! equal
    apply different
    simp only [ActivationHistory.start, equal.1, equal.2]
  have inside := activation.history.functionRun.inFunction activation.before.closed
  change activation.base ≤ state.frame.point.pc ∧
    state.frame.point.pc < activation.base + activation.before.compiled.size at inside
  have current : state.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  have bound := inside.2
  rw [← activation.before.end_pc] at bound
  obtain ⟨unchanged, kept, moved⟩ := activation.paired.unchanged_position separates inside.1 bound
  have entry : activation.after.entry = activation.before.entry := by
    apply Option.some.inj
    rw [← activation.after.entryRead, ← activation.before.entryRead, unchanged]
  have linkedCode : ReferenceRelocation edit.pcLayout activation.originalFunction
      activation.optimizedFunction activation.base activation.relocated activation.before.link
      activation.after.link := by
    rw [activation.originalLink, activation.optimizedLink]
    refine ⟨(FunctionPlacement.header activation.paired).modAtom, ?_, ?_,
      FunctionPlacement.block_location activation.paired, edit.linked_callee,
      edit.linked_export_ids, ?_, edit.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
    · rw [unchanged]
    · intro row
      rw [unchanged]
    · rw [linked.closureRelocation]
      exact edit.pcLayout.closure_signatures _
  refine ⟨current.symm ▸ kept, ?_⟩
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


structure ScanSound {linked : LinkedGvn run source target} (runtime : Runtime World) : Prop where
  checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original
  fits : instructionCount run.original.blocks.val < 2 ^ 32
  verifierEdgesFit : ∀ graph, ssa.verify.build_segments run.original = .ok graph →
    graph.slist.val.length < 2 ^ 32
  resolved : ScopedAliases linked.selected.original runtime run.resolved
  marks : CachedDeletionMarks linked.selected.original runtime run.marks
  operands : ScannedOperands linked.selected.original runtime run.scanned

private theorem matching_operand {mask : Nat → Bool} {source target : RegFile}
    (related : RegistersAgree mask source target) {a b : Operand}
    (live : ∀ index ∈ operandSlots b, mask index = false)
    (same : b.read (forgetRegisters mask source) = a.read source) :
    b.read target = a.read source := by
  have kept : RegistersAgree mask (forgetRegisters mask source) target := by
    intro index present
    simpa only [forgetRegisters, present, Bool.false_eq_true, ite_false] using related index present
  exact (kept.read live).symm.trans same

private theorem selected_retained_reads {linked : LinkedGvn run source target}
    (sound : ScanSound (linked := linked) runtime)
    {initial : Process World} {args : List FullVal} {state : State World} {targetRegs : RegFile}
    (walk : ReachableReferenceRun linked.selected.original.cfg runtime source initial args state.stack state)
    (registers : RegistersAgree
      (deletedSlot run.original run.marks linked.selected.original.entry.params.val) state.frame.regs targetRegs)
    {block : Block} (sourceAt : (source.blocks state.currentModule)[state.frame.point.pc]? = some block)
    (lookup : ReferenceInstructionAt linked.selected.original state.frame.point.pc block)
    (retained : run.keepPc run.referenceBase state.currentModule state.frame.point.pc = true) :
    ∃ rewrite : Operand → Operand,
      (∀ argument ∈ blockOperands block, (rewrite argument).read targetRegs = argument.read state.frame.regs) ∧
      ((target.blocks state.currentModule)[run.pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock (run.pcLayout state.currentModule) rewrite block) ∨
       ∃ condOp yesEdge noEdge truth,
         block = .control (.condBr condOp yesEdge noEdge) ∧
         condOp.read state.frame.regs = some (.bool truth) ∧
         (target.blocks state.currentModule)[run.pcLayout state.currentModule state.frame.point.pc]? =
           some (.control (.condBr (.constant (.bool true))
             ⟨run.pcLayout state.currentModule (if truth then yesEdge else noEdge).target,
               (if truth then yesEdge else noEdge).arguments.map (fun pair => (pair.1, rewrite pair.2))⟩
             ⟨run.pcLayout state.currentModule (if truth then yesEdge else noEdge).target,
               (if truth then yesEdge else noEdge).arguments.map (fun pair => (pair.1, rewrite pair.2))⟩))) := by
  have moduleAt : state.currentModule = run.original.mod_atom.val := walk.run.functionRun.inModule
  cases lookup with
  | instruction row column b instruction actual atRow atColumn pc decoded =>
    have within := (List.getElem?_eq_some_iff.mp atColumn).1
    have flag := run.keepPc_instruction run.referenceBase atRow within.le
    rw [moduleAt, pc, flag, ite_eq_left within] at retained
    obtain ⟨found, snapshot, aliasSound, readSource, readTarget⟩ :=
      linked.selected.instruction sound.operands sound.resolved atRow atColumn retained
    rw [moduleAt, pc, readSource] at sourceAt
    cases Option.some.inj sourceAt
    refine ⟨selectedOperandRewrite linked.selected.original.entry.params.val run.resolved snapshot, ?_, .inl ?_⟩
    · intro argument belongs
      apply matching_operand registers (selected_instruction_operand_live run sound.checked sound.fits
        decoded snapshot belongs)
      exact selected_instruction_reads sound.checked sound.fits sound.verifierEdgesFit atRow atColumn
        decoded walk.run pc sound.resolved aliasSound belongs
    · rwa [moduleAt, pc]
  | terminator row b term atRow pc decoded =>
    obtain ⟨original, readSource, selTerm⟩ := linked.selected.terminator atRow
    rw [moduleAt, pc, readSource] at sourceAt
    obtain rfl := Block.control.inj (Option.some.inj sourceAt)
    have hreads : ∀ argument ∈ blockOperands (.control original),
        (rewriteReferenceOperand linked.selected.original.entry.params.val run.resolved argument).read targetRegs =
          argument.read state.frame.regs := by
      intro argument belongs
      apply matching_operand registers (selected_terminator_operand_live run sound.checked sound.fits
        decoded belongs)
      exact selected_terminator_reads sound.checked sound.fits sound.verifierEdgesFit atRow
        decoded walk.run pc sound.resolved belongs
    cases selTerm with
    | unchanged readTarget =>
      refine ⟨rewriteReferenceOperand linked.selected.original.entry.params.val run.resolved, hreads, .inl ?_⟩
      rwa [moduleAt, pc]
    | @folded bUsize kp karm g preds origCond cond _ _ _ _ truth yesEdge noEdge
        hbUsize hBlockTerm hCondR builtG countedPreds known _ domOk origEq readTarget =>
      have condHolds : (CoreToFullSsa.operand linked.selected.original.entry.params.val origCond).read
          state.frame.regs = some (.bool truth) := by
        exact gvn_dom_branch_condition_holds linked.selected.original runtime sound.checked sound.fits
          sound.verifierEdgesFit sound.resolved sound.marks walk
          (by simpa [hbUsize] using atRow) (by simpa [hbUsize] using pc) hBlockTerm hCondR
          builtG countedPreds known domOk
      refine ⟨rewriteReferenceOperand linked.selected.original.entry.params.val run.resolved, hreads, .inr ?_⟩
      refine ⟨CoreToFullSsa.operand linked.selected.original.entry.params.val origCond,
        yesEdge, noEdge, truth, congrArg Block.control origEq, condHolds, ?_⟩
      rwa [moduleAt, pc]

/-- A selected activation has the actual reference history of the edit's
source function, independently of the optimization's register mask. -/
theorem ActivationHistory.selected_reachable_run {linked : LinkedReference edit source target}
    {state : State World} (activation : ActivationHistory linked runtime state)
    (code : ReferenceFunctionCode source edit.original edit.referenceBase)
    (resolver : code.resolve = fun _ => none) (linker : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (selected : activation.start = ⟨edit.original.mod_atom.val, edit.referenceBase⟩) :
    ∃ (initial : Process World) (args : List FullVal),
      ReachableReferenceRun code.cfg runtime source initial args state.stack state := by
  have sameMod := congrArg Point.modAtom selected
  have sameBase := congrArg Point.pc selected
  change activation.originalFunction.mod_atom.val = edit.original.mod_atom.val at sameMod
  change activation.base = edit.referenceBase at sameBase
  obtain ⟨original, _⟩ := function_placement_selected_of_entry activation.paired
    activation.before code sameMod sameBase
  obtain ⟨fSame, baseSame⟩ := Prod.mk.inj original
  refine ⟨activation.initialProcess, activation.initialArgs, ?_⟩
  cases activation with
  | mk f g base relocated before after pair resolve resolve' link link' initial args history =>
    dsimp only at fSame baseSame ⊢
    subst f base
    have codeEq := ReferenceFunctionCode.eq_of_link
      (resolve.trans resolver.symm) (link.trans linker.symm)
    exact codeEq ▸ history

theorem ActivationHistory.selected_run {linked : LinkedReference edit source target}
    {state : State World} (activation : ActivationHistory linked runtime state)
    (code : ReferenceFunctionCode source edit.original edit.referenceBase)
    (resolver : code.resolve = fun _ => none) (linker : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (selected : activation.start = ⟨edit.original.mod_atom.val, edit.referenceBase⟩) :
    ∃ (initial : Process World) (args : List FullVal),
      ReferenceRun code.cfg runtime source initial args state.stack state := by
  obtain ⟨initial, args, history⟩ := activation.selected_reachable_run code resolver linker selected
  exact ⟨initial, args, history.run⟩

private theorem ActivationHistory.selected_coordinates {linked : LinkedGvn run source target}
    {state : State World} (activation : ActivationHistory linked.reference runtime state)
    (selected : activation.start = ⟨run.original.mod_atom.val, run.referenceBase⟩) :
    ∃ (initial : Process World) (args : List FullVal),
      ReachableReferenceRun linked.selected.original.cfg runtime source initial args state.stack state ∧
        activation.mask = deletedSlot run.original run.marks linked.selected.original.entry.params.val := by
  obtain ⟨initial, args, walk⟩ := activation.selected_reachable_run linked.selected.original
    linked.selected.originalResolve linked.selected.originalLink selected
  refine ⟨initial, args, walk, ?_⟩
  change linked.maskAt activation.start = _
  exact ite_eq_left selected

theorem ActivationHistory.retained_code {linked : LinkedGvn run source target}
    (sound : ScanSound (linked := linked) runtime)
    {state : State World} (activation : ActivationHistory linked.reference runtime state)
    {regs : RegFile} (agrees : RegistersAgree activation.mask state.frame.regs regs)
    (retained : run.keepPc run.referenceBase state.currentModule state.frame.point.pc = true) :
    ∃ (block : Block) (rewrite : Operand → Operand),
      (source.blocks state.currentModule)[state.frame.point.pc]? = some block ∧
      (∀ argument ∈ blockOperands block, (rewrite argument).read regs = argument.read state.frame.regs) ∧
      ((target.blocks state.currentModule)[run.pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock (run.pcLayout state.currentModule) rewrite block) ∨
       ∃ condOp yesEdge noEdge truth,
         block = .control (.condBr condOp yesEdge noEdge) ∧
         condOp.read state.frame.regs = some (.bool truth) ∧
         (target.blocks state.currentModule)[run.pcLayout state.currentModule state.frame.point.pc]? =
           some (.control (.condBr (.constant (.bool true))
             ⟨run.pcLayout state.currentModule (if truth then yesEdge else noEdge).target,
               (if truth then yesEdge else noEdge).arguments.map (fun pair => (pair.1, rewrite pair.2))⟩
             ⟨run.pcLayout state.currentModule (if truth then yesEdge else noEdge).target,
               (if truth then yesEdge else noEdge).arguments.map (fun pair => (pair.1, rewrite pair.2))⟩))) := by
  by_cases selected : activation.start = ⟨run.original.mod_atom.val, run.referenceBase⟩
  · obtain ⟨initial, args, history, mask⟩ := activation.selected_coordinates selected
    rw [mask] at agrees
    have modAtom : state.currentModule = run.original.mod_atom.val := history.run.functionRun.inModule
    obtain ⟨block, read, atInstruction⟩ := linked.selected.original.instruction_location
      (history.run.functionRun.inFunction linked.selected.original.closed)
    rw [← modAtom] at read
    obtain ⟨rewrite, reads, after⟩ := selected_retained_reads sound history agrees read atInstruction retained
    exact ⟨block, rewrite, read, reads, after⟩
  · obtain ⟨block, read, atInstruction⟩ := activation.location
    have lowered : (target.blocks state.currentModule)[run.pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock (run.pcLayout state.currentModule) id block) :=
      (activation.unchanged_code selected atInstruction).2
    have allLive : activation.mask = fun _ => false := by
      change linked.maskAt activation.start = _
      exact ite_eq_right selected
    refine ⟨block, id, read, ?_, .inl lowered⟩
    intro argument member
    exact (agrees.read (live := fun index _ => by rw [allLive]) (operand := argument)).symm

theorem StateAgreement.eraseSource {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {before after target : State World}
    (same : StateAgreement layout mask masks before target)
    (stack : after.stack = before.stack) (process : after.process = before.process)
    (images : projectDuplicateFrame layout mask after = projectDuplicateFrame layout mask before) :
    StateAgreement layout mask masks after target := by
  refine ⟨⟨?_, ?_⟩, stack.symm ▸ same.callers, same.process.trans process.symm⟩
  · have frames := congrArg (fun s : State World => {s.frame with regs := after.frame.regs}) images
    change layout.frame after.frame =
      {layout.frame before.frame with regs := after.frame.regs} at frames
    exact (congrArg (fun f : Frame => {f with regs := after.frame.regs}) same.frame.control).trans frames.symm
  · have regs := congrArg (fun s : State World => s.frame.regs) images
    change forgetRegisters mask after.frame.regs = forgetRegisters mask before.frame.regs at regs
    exact RegistersAgree.of_forget_eq (regs.trans same.frame.registers.forget_eq)

private theorem erase_production_duplicate {linked : LinkedGvn run source target}
    (sound : ScanSound (linked := linked) runtime)
    {before compared : State World} (related : RelatedExecution linked.reference runtime before compared)
    (omitted : run.keepPc run.referenceBase before.currentModule before.frame.point.pc = false) :
    ∃ after, step runtime source before = .next [] after ∧
      RelatedExecution linked.reference runtime after compared ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 := by
  obtain ⟨reached, activation, masks, saved, agrees⟩ := related
  have selected : activation.start = ⟨run.original.mod_atom.val, run.referenceBase⟩ := by
    by_contra different
    obtain ⟨block, _, atBlock⟩ := activation.location
    have kept : run.keepPc run.referenceBase before.currentModule before.frame.point.pc = true :=
      (activation.unchanged_code different atBlock).1
    rw [omitted] at kept
    contradiction
  obtain ⟨initial, arguments, walk, mask⟩ := activation.selected_coordinates selected
  have inModule : before.currentModule = run.original.mod_atom.val := walk.run.functionRun.inModule
  obtain ⟨block, _, atBlock⟩ := linked.selected.original.instruction_location
    (walk.run.functionRun.inFunction linked.selected.original.closed)
  cases atBlock with
  | terminator row block term rowAt pc lowered =>
    have kept := run.keepPc_instruction run.referenceBase rowAt (Nat.le_refl block.instrs.val.length)
    rw [inModule, pc, kept, ite_eq_right (Nat.lt_irrefl _)] at omitted
    contradiction
  | instruction row column block instruction actual rowAt columnAt pc lowered =>
    have within := (List.getElem?_eq_some_iff.mp columnAt).1
    rw [inModule, pc, run.keepPc_instruction run.referenceBase rowAt within.le,
      ite_eq_left within] at omitted
    obtain ⟨after, full, localStep, advanced, _, stack, process, images⟩ :=
      selected_duplicate_step (retainedAt_false_iff.mp omitted) sound.marks walk.run pc
    have noHandlers := (empty_reference_handlers linked.sourceTranslation reached).1
    obtain ⟨next, sameMask⟩ := activation.localStep reached noHandlers localStep
    have relocated : StateAgreement run.pcLayout activation.mask masks after compared :=
      StateAgreement.eraseSource (layout := run.pcLayout) agrees stack process (by simpa only [mask] using images)
    rw [← sameMask] at relocated
    exact ⟨after, full, ⟨.next reached full, next, masks, stack.symm ▸ saved, relocated⟩,
      (scopedStep_next.mp localStep).2.2.2.symm, advanced⟩

theorem replay_to_kept {linked : LinkedReference edit source target}
    (erase : ∀ {a b : State World}, RelatedExecution linked runtime a b →
      edit.keepPc edit.referenceBase a.currentModule a.frame.point.pc = false →
      ∃ after, step runtime source a = .next [] after ∧ RelatedExecution linked runtime after b ∧
        after.currentModule = a.currentModule ∧ after.frame.point.pc = a.frame.point.pc + 1)
    {before compared : State World} (related : RelatedExecution linked runtime before compared) :
    ∃ n ready, Segment (step runtime source) before n [] ready ∧
      RelatedExecution linked runtime ready compared ∧
      edit.keepPc edit.referenceBase ready.currentModule ready.frame.point.pc = true := by
  cases kept : edit.keepPc edit.referenceBase before.currentModule before.frame.point.pc with
  | true => exact ⟨0, before, .nil before, related, kept⟩
  | false =>
    obtain ⟨after, takes, stays, inModule, advanced⟩ := erase related kept
    obtain ⟨n, ready, later, still, retained⟩ := replay_to_kept erase stays
    exact ⟨n + 1, ready, .cons takes later, still, retained⟩
termination_by (source.blocks before.currentModule).size - before.frame.point.pc
decreasing_by
  obtain ⟨_, activation, _, _, _⟩ := related
  obtain ⟨_, read, _⟩ := activation.location
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  rw [inModule, advanced]
  omega

theorem replay_to_retained {linked : LinkedGvn run source target}
    (sound : ScanSound (linked := linked) runtime)
    {before compared : State World} (related : RelatedExecution linked.reference runtime before compared) :
    ∃ n ready, Segment (step runtime source) before n [] ready ∧
      RelatedExecution linked.reference runtime ready compared ∧
      run.keepPc run.referenceBase ready.currentModule ready.frame.point.pc = true :=
  replay_to_kept (erase_production_duplicate sound) related

end BeamcProofs.Opt.FullPassSound.Gvn
