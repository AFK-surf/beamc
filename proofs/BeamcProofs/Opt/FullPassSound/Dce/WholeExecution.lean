import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Dce.EdgeExecution
import BeamcProofs.Opt.FullPassSound.Dce.OmittedExecution
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Ssa (termTargets)
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc)
open Compaction (blockOperands)
open Gvn (ActivationAgreement ActivationHistory LinkedReference ReferenceEditCode ReferenceFunctionCode
  ReferenceInstructionAt RelatedExecution StateAgreement RegistersAgree StepAgreement
  ReferenceExternalEntries MatchedMachineResult empty_reference_handlers instructionCount
  retained_exec_matches local_activation_match local_conditional replay_to_kept)

variable {input optimized : ssa.SsaProgram} {index : Usize}
  {run : DceExecution input optimized index} {source target : Program}

/-- The extra semantic obligations apply to source states reachable from a
legal export. They cover successful omitted primitives. The reads made by the
source-only arguments of the selected normal edge follow
(`normal_terminator_readable`), since every reachable entry of the edited
function receives its arguments (`lowered_entry_readable`); for that the
function table keeps each function at its own id and the exports that enter
the function take its arity. -/
structure DceInputDomain (run : DceExecution input optimized index) (source : Program) : Prop where
  verified : BeamcProofs.Opt.Preserve.VerifiedFacts run.original
  instructionsFit : instructionCount run.original.blocks.val < 2 ^ 32
  blocksFit : run.original.blocks.val.length ≤ 2 ^ 32
  declarations : checkClosureDeclarations input optimized = true
  silent : ∀ {World : Type} (runtime : Runtime World) (state : State World) (body : PrimBlock),
    ProgramReachable runtime source state →
    run.edit.keepPc run.edit.referenceBase state.currentModule state.frame.point.pc = false →
    (source.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body) →
    SilentPrimitive runtime state body
  segmentsFit : ∀ graph, ssa.verify.build_segments run.original = .ok graph → graph.slist.val.length < 2 ^ 32
  ids : Gvn.FunctionIds input
  exported : Gvn.ExportArity input source run.original

noncomputable def omittedSlots (run : DceExecution input optimized index) (point : Point) : Nat → Bool :=
  if point = ⟨run.original.mod_atom.val, run.edit.referenceBase⟩ then
    fun slot => !liveSlot run.selection.live run.selection.entry.params.val slot
  else fun _ => false

noncomputable def DceExecution.reference (run : DceExecution input optimized index)
    (domain : DceInputDomain run source) (external : Exports)
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) :
    LinkedReference run.edit source target :=
  ⟨external, before, after, entries, run.linked_closures domain.declarations, omittedSlots run⟩

variable {domain : DceInputDomain run source} {external : Exports}
  {before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source}
  {after : Extracted.CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target}
  {entries : ReferenceExternalEntries input external}
  {runtime : Runtime World}

local notation "linked" => run.reference domain external before after entries

private theorem selected_location (code : ReferenceEditCode run.edit source target)
    {state : State World} (activation : ActivationHistory linked runtime state)
    (selected : activation.start = ⟨run.original.mod_atom.val, run.edit.referenceBase⟩) :
    state.currentModule = run.original.mod_atom.val ∧
      ∃ body, (source.blocks state.currentModule)[state.frame.point.pc]? = some body ∧
        ReferenceInstructionAt code.original state.frame.point.pc body := by
  obtain ⟨_, _, walk⟩ := activation.selected_run code.original code.originalResolve code.originalLink selected
  have here : state.currentModule = run.original.mod_atom.val := walk.functionRun.inModule
  refine ⟨here, ?_⟩
  change state.currentModule = run.edit.original.mod_atom.val at here
  rw [here]
  exact code.original.instruction_location (walk.functionRun.inFunction code.original.closed)

private theorem selected_mask (code : ReferenceEditCode run.edit source target)
    {state : State World} (activation : ActivationHistory linked runtime state)
    (selected : activation.start = ⟨run.original.mod_atom.val, run.edit.referenceBase⟩) :
    activation.mask = fun slot => !liveSlot run.selection.live code.original.entry.params.val slot := by
  change omittedSlots run activation.start = _
  rw [omittedSlots, ite_eq_left selected, source_entry_params (run := run) code.original]

private theorem erase_omission (code : ReferenceEditCode run.edit source target)
    {state compared : State World} (related : RelatedExecution linked runtime state compared)
    (erased : run.edit.keepPc run.edit.referenceBase state.currentModule state.frame.point.pc = false) :
    ∃ next, step runtime source state = .next [] next ∧
      RelatedExecution linked runtime next compared ∧
      next.currentModule = state.currentModule ∧ next.frame.point.pc = state.frame.point.pc + 1 := by
  obtain ⟨reachable, activation, masks, saved, relation⟩ := related
  have selected : activation.start = ⟨run.original.mod_atom.val, run.edit.referenceBase⟩ := by
    by_contra different
    obtain ⟨_, _, atCode⟩ := activation.location
    have retained := (activation.unchanged_code different atCode).1
    rw [erased] at retained
    contradiction
  obtain ⟨inModule, body, read, coordinate⟩ := selected_location code activation selected
  have mask := selected_mask code activation selected
  have empty := (empty_reference_handlers before reachable).1
  cases coordinate with
  | terminator row block term atRow pc compile =>
    have kept := run.edit.keepPc_instruction run.edit.referenceBase atRow
      (Nat.le_refl block.instrs.val.length)
    have erase := erased
    change state.currentModule = run.edit.original.mod_atom.val at inModule
    rw [inModule, pc, kept, ite_eq_right (Nat.lt_irrefl _)] at erase
    contradiction
  | instruction row col block ins body atRow atIns pc lowered =>
    have inside := (List.getElem?_eq_some_iff.mp atIns).1
    have atColumn := run.edit.keepPc_instruction run.edit.referenceBase atRow inside.le
    have discarded := erased
    change state.currentModule = run.edit.original.mod_atom.val at inModule
    rw [inModule, pc, atColumn, ite_eq_left inside] at discarded
    obtain ⟨primitive, rfl, dead⟩ := omitted_primitive run.selection atRow atIns lowered discarded
    obtain ⟨regs, primitiveStep, image⟩ := replay_silent_primitive runtime state primitive
      (run.edit.keepPc run.edit.referenceBase) activation.mask erased
      (fun slot member => by rw [mask]; simp only [dead slot member, Bool.not_false])
      (domain.silent runtime state primitive reachable erased read)
    let next := state.advance.withRegs regs
    have changeStep : step runtime source state = .next [] next := by
      simpa only [step, read, exec, next] using primitiveStep
    have localStep : ssaLocalStep runtime source state = .next [] next :=
      scopedStep_next.mpr ⟨changeStep, by simp only [ssaLocalPoint, read, Option.any_some]; rfl, rfl, rfl⟩
    obtain ⟨continued, stable⟩ := activation.localStep reachable empty localStep
    have same : StateAgreement run.edit.pcLayout activation.mask masks next compared :=
      relation.eraseSource rfl rfl image
    rw [← stable] at same
    exact ⟨next, changeStep, ⟨.next reachable changeStep, continued, masks, saved, same⟩, rfl, rfl⟩

private theorem kept_step (code : ReferenceEditCode run.edit source target)
    {state compared : State World} (related : RelatedExecution linked runtime state compared)
    (retained : run.edit.keepPc run.edit.referenceBase state.currentModule state.frame.point.pc = true) :
    MatchedMachineResult (ActivationAgreement linked runtime) (step runtime source state)
      (step runtime target compared) := by
  obtain ⟨reachable, activation, masks, saved, relation⟩ := related
  have empty := empty_reference_handlers before reachable
  have targetModule := relation.moduleAtom
  have targetPc : compared.frame.point.pc = run.edit.pcLayout state.currentModule state.frame.point.pc :=
    congrArg Point.pc relation.point
  have generic (body : Block)
      (old : (source.blocks state.currentModule)[state.frame.point.pc]? = some body)
      (new : (target.blocks state.currentModule)[run.edit.pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock (run.edit.pcLayout state.currentModule) id body))
      (reads : ∀ operand ∈ blockOperands body, operand.read compared.frame.regs = operand.read state.frame.regs) :
      MatchedMachineResult (ActivationAgreement linked runtime) (step runtime source state)
        (step runtime target compared) := by
    have adequacy := Gvn.reference_code_shape before old
    obtain ⟨_, found, coordinate⟩ := activation.location
    cases Option.some.inj (old.symm.trans found)
    have direct := coordinate.direct_entry activation.originalLink activation.originalResolve
    have moduleAt : state.currentModule = activation.originalFunction.mod_atom.val :=
      activation.history.functionRun.inModule
    rw [← moduleAt] at direct
    rw [step, step, old, targetModule, targetPc, new]
    exact retained_exec_matches activation reachable saved relation empty old adequacy direct retained id reads
  by_cases selected : activation.start = ⟨run.original.mod_atom.val, run.edit.referenceBase⟩
  · obtain ⟨moduleAt, body, read, coordinate⟩ := selected_location code activation selected
    have mask := selected_mask code activation selected
    have definitions := run.selection.verified_definitions domain.verified domain.instructionsFit
    have reads_live (body : Block)
        (live : ∀ slot ∈ (blockOperands body).flatMap operandSlots,
          liveSlot run.selection.live code.original.entry.params.val slot = true) :
        ∀ arg ∈ blockOperands body, arg.read compared.frame.regs = arg.read state.frame.regs := by
      intro arg present
      apply Eq.symm
      apply relation.frame.registers.read
      intro slot read
      rw [mask]
      simp only [live slot (List.mem_flatMap.mpr ⟨arg, present, read⟩), Bool.not_true]
    cases coordinate with
    | instruction row column block instruction body atRow atInstr pc lowered =>
      have inside := (List.getElem?_eq_some_iff.mp atInstr).1
      have kept := retained
      have atColumn := run.edit.keepPc_instruction run.edit.referenceBase atRow inside.le
      change state.currentModule = run.edit.original.mod_atom.val at moduleAt
      rw [moduleAt, pc, atColumn, ite_eq_left inside] at kept
      apply generic body read
      · rw [moduleAt, pc]
        exact run.selected_instruction code domain.declarations atRow atInstr kept lowered
      · exact reads_live body (retained_instruction_reads run.selection domain.verified definitions
          domain.blocksFit domain.instructionsFit atRow atInstr kept lowered)
    | terminator row block body atRow pc lowered =>
      have new := run.selected_terminator code domain.declarations domain.blocksFit atRow lowered
      by_cases exit : termTargets block.term = []
      · apply generic (.control body) read
        · rw [moduleAt, pc]
          rw [loweredExit, ite_eq_left exit] at new
          exact new
        · exact reads_live (.control body) (retained_exit_reads run.selection domain.verified atRow exit lowered)
      · rw [code.originalResolve] at lowered
        have supported := reference_supported code.original
        obtain ⟨cond, yes, no, rfl⟩ := normal_terminator_shape exit
          (supported _ (List.mem_of_getElem? atRow)) lowered
        obtain ⟨initial, actuals, history⟩ := activation.selected_reachable_run code.original
          code.originalResolve code.originalLink selected
        have filled : code.original.entry.params.val.length ≤ actuals.length := by
          rw [code.original.entry_arity]
          exact history.filled reachable (Gvn.lowered_entry_readable before domain.verified domain.instructionsFit
            domain.ids domain.exported _ run.edit.selected_locations.1)
        have readable := normal_terminator_readable code.original code.originalResolve domain.verified
          domain.instructionsFit domain.segmentsFit atRow exit (supported _ (List.mem_of_getElem? atRow))
          lowered
          history.run filled pc (liveSlot run.selection.live code.original.entry.params.val)
        have relation' := relation
        rw [mask] at relation'
        have direction (pc : Nat) : run.edit.pcLayout state.currentModule pc ≤ compared.frame.point.pc ↔
            pc ≤ state.frame.point.pc := by
          rw [targetPc]
          exact Compaction.jump_direction _ _ _ retained
        have matchStep := normal_terminator_match run.selection definitions domain.blocksFit supported
          (fun _ member => verified_parameter_width domain.verified domain.instructionsFit member)
          atRow exit lowered relation' readable direction runtime source target
        rw [← mask] at matchStep
        have nextCode : (target.blocks state.currentModule)[run.edit.pcLayout state.currentModule state.frame.point.pc]? =
            some (loweredExit (run.edit.pcLayout state.currentModule) (liveSlot run.selection.live
              code.original.entry.params.val) block.term (.condBr cond yes no)) := by
          rw [moduleAt, pc]
          exact new
        rw [step, step, read, targetModule, targetPc, nextCode]
        exact local_activation_match activation reachable saved empty.1 read rfl
          (local_conditional runtime source state cond yes no) matchStep
  · obtain ⟨body, read, coordinate⟩ := activation.location
    have allLive : activation.mask = fun _ => false := by
      change omittedSlots run activation.start = _
      exact ite_eq_right selected
    apply generic body read (activation.unchanged_code selected coordinate).2
    intro operand _
    exact (relation.frame.registers.read (operand := operand) (fun slot _ => by rw [allLive])).symm

theorem replay (code : ReferenceEditCode run.edit source target)
    {state compared : State World} (matched : RelatedExecution linked runtime state compared) :
    ∃ count ready, Segment (step runtime source) state count [] ready ∧
      ProgramReachable runtime source ready ∧
      MatchedMachineResult (ActivationAgreement linked runtime)
        (step runtime source ready) (step runtime target compared) := by
  obtain ⟨count, ready, path, relation, retained⟩ := replay_to_kept (erase_omission code) matched
  exact ⟨count, ready, path, relation.1, kept_step code relation retained⟩

end BeamcProofs.Opt.FullPassSound.Dce
