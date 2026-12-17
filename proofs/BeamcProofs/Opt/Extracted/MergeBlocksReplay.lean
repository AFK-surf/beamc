import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksCode
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPassUnder
import BeamcProofs.Opt.FullPassSound.Gvn.DefinedReads
import BeamcProofs.Opt.FullPassSound.Gvn.ReplayHop
/-
  The in-place half of the merge, `f → f_A`, is a whole-program pass.

  `f → f_A` keeps every PC, so it is a `LinkedReference` edit whose only
  omitted registers are the slots of absorbed parameters in activations of
  `f`. Each source step is matched by exactly one target step:
  * a resolved operand reads the same value (`resolved_read`);
  * the `Jump` into an absorbed row drops arguments that only write omitted
    slots (DCE's `filtered_conditional_match`); the source reads them, since
    they are in scope at the jump and every entry of `f` receives its entry
    arguments (`EntryReadable`);
  * every other activation runs unchanged code.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open Compaction (blockOperands)

/-- The entry parameters of `f`. -/
def entryParams (f : ssa.SsaFunction) : List ssa.ValId :=
  (f.blocks.val.head?.map (·.params.val)).getD []

theorem entryParams_of_code {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : code.entry.params.val = entryParams f := by
  simp [entryParams, code.entryRead]

/-- Only activations of `f` omit registers: the absorbed parameter slots. -/
noncomputable def mergeMask (f : ssa.SsaFunction) (chains : Nat → List Nat) (base : Nat) (point : Point) :
    Nat → Bool :=
  if point = ⟨f.mod_atom.val, base⟩ then absorbedMask f chains (entryParams f) else fun _ => false

/-- Every reachable entry of `f` receives at least its entry arguments. The
dropped jump arguments are then defined: they are in scope at the jump. -/
abbrev EntryReadable (input : ssa.SsaProgram) (source : Program) (f : ssa.SsaFunction) : Prop :=
  FunctionEntryReadable input source f

/-- The lowered edge of a `Jump` binds the target row's parameters to its
arguments. -/
theorem jump_edge_arguments {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {d : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {e : Edge}
    (lowered : CoreToFullSsa.edge f base entry d args.val = some e) :
    ∃ blkD, f.blocks.val[d.val]? = some blkD ∧ e.target = blockPc f base d.val ∧
      e.arguments = (blkD.params.val.zip args.val).map (fun (dst, arg) => (slot entry dst, operand entry arg)) := by
  cases atD : f.blocks.val[d.val]? with
  | none => simp [CoreToFullSsa.edge, atD] at lowered
  | some blkD =>
    simp only [CoreToFullSsa.edge, atD, Option.bind_eq_bind, Option.bind_some] at lowered
    split at lowered
    · cases Option.some.inj lowered
      exact ⟨blkD, rfl, rfl, rfl⟩
    · cases lowered

/-- The linked edit `f → f_A`. -/
noncomputable def mergeLinked {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction}
    {chains : Nat → List Nat} {resolved : Slice ssa.ValId} {source target : Program}
    (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (external : Exports)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs)
      ((absorbedEdit (chains := chains) sourceAt sameHeader rewritten).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) :
    LinkedReference (absorbedEdit (chains := chains) sourceAt sameHeader rewritten) source target :=
  ⟨external, before, after, entries, absorbed_closures sourceAt sameHeader rewritten,
    mergeMask f chains (absorbedEdit (chains := chains) sourceAt sameHeader rewritten).referenceBase⟩

section Replay

variable {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction} {chains : Nat → List Nat}
  {resolved : Slice ssa.ValId}
  {sourceAt : input.functions.val[fi.val]? = some f} {sameHeader : fs = { f with blocks := fs.blocks }}
  {rewritten : RewrittenBlocks resolved f.blocks fs.blocks} {source target : Program}
  {external : Exports}

local notation "mergeEdit" => absorbedEdit (chains := chains) sourceAt sameHeader rewritten

theorem absorbed_keepPc (base modAtom pc : Nat) : (mergeEdit).keepPc base modAtom pc = true := by
  unfold FunctionEdit.keepPc
  split
  · exact keepRows_all _ _
  · rfl

variable {World : Type} {runtime : Runtime World} {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}


/-- **The in-place step.** Each source step of a related pair is matched by
exactly one target step. -/
theorem merge_kept_step (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs)
      ((mergeEdit).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode mergeEdit source target)
    (aliases : ScopedAliases code.original runtime resolved)
    (live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w → ¬ AbsorbedParam f chains w)
    (entered : EntryReadable input source f)
    {state compared : State World} (related : RelatedExecution (mergeLinked (chains := chains) sourceAt sameHeader rewritten external before after entries) runtime state compared) :
    MatchedMachineResult (ActivationAgreement (mergeLinked (chains := chains) sourceAt sameHeader rewritten external before after entries) runtime) (step runtime source state)
      (step runtime target compared) := by
  obtain ⟨reachable, activation, masks, saved, relation⟩ := related
  have empty := empty_reference_handlers before reachable
  have targetModule := relation.moduleAtom
  have targetPc : compared.frame.point.pc = (mergeEdit).pcLayout state.currentModule state.frame.point.pc :=
    congrArg Point.pc relation.point
  have retained := absorbed_keepPc (chains := chains) (sourceAt := sourceAt) (sameHeader := sameHeader)
    (rewritten := rewritten) (mergeEdit).referenceBase state.currentModule state.frame.point.pc
  have generic (body : Block) (rewrite : Operand → Operand)
      (old : (source.blocks state.currentModule)[state.frame.point.pc]? = some body)
      (new : (target.blocks state.currentModule)[(mergeEdit).pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock ((mergeEdit).pcLayout state.currentModule) rewrite body))
      (reads : ∀ arg ∈ blockOperands body, (rewrite arg).read compared.frame.regs = arg.read state.frame.regs) :
      MatchedMachineResult (ActivationAgreement (mergeLinked (chains := chains) sourceAt sameHeader rewritten external before after entries) runtime) (step runtime source state)
        (step runtime target compared) := by
    have adequacy := reference_code_shape before old
    obtain ⟨_, found, coordinate⟩ := activation.location
    cases Option.some.inj (old.symm.trans found)
    have direct := coordinate.direct_entry activation.originalLink activation.originalResolve
    have moduleAt : state.currentModule = activation.originalFunction.mod_atom.val :=
      activation.history.functionRun.inModule
    rw [← moduleAt] at direct
    rw [step, step, old, targetModule, targetPc, new]
    exact retained_exec_matches activation reachable saved relation empty old adequacy direct retained rewrite reads
  by_cases selected : activation.start = ⟨f.mod_atom.val, (mergeEdit).referenceBase⟩
  · obtain ⟨initial, actuals, history⟩ := activation.selected_reachable_run code.original code.originalResolve
      code.originalLink selected
    have run := history.run
    have moduleAt : state.currentModule = f.mod_atom.val := run.functionRun.inModule
    obtain ⟨body, read, coordinate⟩ : ∃ body, (source.blocks state.currentModule)[state.frame.point.pc]? =
        some body ∧ ReferenceInstructionAt code.original state.frame.point.pc body := by
      rw [moduleAt]
      exact code.original.instruction_location (run.functionRun.inFunction code.original.closed)
    have mask : activation.mask = absorbedMask f chains code.original.entry.params.val := by
      change mergeMask f chains _ activation.start = _
      rw [mergeMask, if_pos selected, entryParams_of_code code.original]
      rfl
    have agree : RegistersAgree (absorbedMask f chains code.original.entry.params.val)
        state.frame.regs compared.frame.regs := mask ▸ relation.frame.registers
    cases coordinate with
    | instruction row column blk instruction body atRow atInstr pc lowered =>
      apply generic body (rewriteReferenceOperand code.original.entry.params.val resolved) read
      · rw [moduleAt, pc]
        exact absorbed_code_instruction held counted typed code atRow atInstr lowered
      · intro arg member
        exact resolved_instruction_reads code.original accepted fits edgesFit aliases live atRow atInstr lowered
          run pc agree member
    | terminator row blk body atRow pc lowered =>
      have new := absorbed_code_terminator held counted code atRow lowered
      by_cases gone : jumpsAbsorbed chains blk.term = true
      · obtain ⟨d, args, jump, dGone⟩ : ∃ d args, blk.term = .Jump d args ∧ absorbed chains d.val = true := by
          cases hT : blk.term with
          | Jump d args => exact ⟨d, args, rfl, by simpa [jumpsAbsorbed, hT] using gone⟩
          | _ => simp [jumpsAbsorbed, hT] at gone
        rw [if_pos gone] at new
        have lowered' := lowered
        rw [code.originalResolve, jump] at lowered'
        obtain ⟨e, eLowered, rfl⟩ := Dce.normal_jump_lowering lowered'
        obtain ⟨blkD, atD, eTarget, eArguments⟩ := jump_edge_arguments eLowered
        let live := fun s => !absorbedMask f chains code.original.entry.params.val s
        have flip : (fun s => !live s) = activation.mask := by
          funext s
          simp only [live, Bool.not_not, mask]
        have relation' : StateAgreement (mergeEdit).pcLayout (fun s => !live s) masks state compared := by
          rw [flip]
          exact relation
        have direction (pc : Nat) : (mergeEdit).pcLayout state.currentModule pc ≤ compared.frame.point.pc ↔
            pc ≤ state.frame.point.pc := by
          rw [targetPc]
          exact Compaction.jump_direction _ _ _ retained
        have empty' : chains d.val = [] := List.isEmpty_iff.mp dGone
        have dInside : d.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp atD).1
        have masked (pair : Nat × Operand) (member : pair ∈ e.arguments) : live pair.1 = false := by
          rw [eArguments] at member
          obtain ⟨⟨p, x⟩, inZip, rfl⟩ := List.mem_map.mp member
          obtain ⟨k, atK, _⟩ := zip_member inZip
          simp only [live, absorbedMask, Bool.not_eq_false', decide_eq_true_eq]
          exact ⟨p, ⟨d.val, k, blkD, empty', dInside, atD, atK⟩, rfl⟩
        have kept (flag : Bool) : Dce.RetainedArguments live state.frame.regs compared.frame.regs
            (if flag then e else e) := by
          intro slot arg member isLive
          cases flag <;> simp only [ite_true, Bool.false_eq_true, ite_false] at member <;>
            simp [masked _ member] at isLive
        have dropped (flag : Bool) (_ : (Operand.constant (FullVal.bool true)).read state.frame.regs =
            some (.bool flag)) : Dce.DroppedArgumentsReadable live state.frame.regs (if flag then e else e) := by
          intro slot arg member _
          have member' : (slot, arg) ∈ e.arguments := by cases flag <;> simpa using member
          have filled : code.original.entry.params.val.length ≤ actuals.length := by
            rw [code.original.entry_arity]
            exact history.filled reachable (entered _ (mergeEdit).selected_locations.1)
          exact code.original.edge_argument_defined accepted fits edgesFit atRow lowered run filled pc (.inl rfl)
            ⟨d, args.val, eLowered⟩ member'
        have matchStep := Dce.filtered_conditional_match relation' runtime source target
          (.constant (.bool true)) e e rfl kept dropped (fun flag => direction _)
        rw [flip] at matchStep
        have targetCode : (target.blocks state.currentModule)[(mergeEdit).pcLayout state.currentModule
            state.frame.point.pc]? = some (.control (.condBr (.constant (.bool true))
              (Dce.filterEdge ((mergeEdit).pcLayout state.currentModule) live e)
              (Dce.filterEdge ((mergeEdit).pcLayout state.currentModule) live e))) := by
          rw [moduleAt, pc]
          exact new
        rw [step, step, read, targetModule, targetPc, targetCode]
        exact local_activation_match activation reachable saved empty.1 read rfl
          (local_conditional runtime source state (.constant (.bool true)) e e) matchStep
      · rw [if_neg gone] at new
        apply generic (.control body) (rewriteReferenceOperand code.original.entry.params.val resolved) read
        · rw [moduleAt, pc]
          exact new
        · intro arg member
          exact resolved_terminator_reads code.original accepted fits edgesFit aliases live atRow lowered
            run pc agree member
  · obtain ⟨body, read, coordinate⟩ := activation.location
    have allLive : activation.mask = fun _ => false := by
      change mergeMask f chains _ activation.start = _
      exact if_neg selected
    apply generic body id read (activation.unchanged_code selected coordinate).2
    intro operand _
    exact (relation.frame.registers.read (operand := operand) (fun slot _ => by rw [allLive])).symm

theorem merge_replay (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs)
      ((mergeEdit).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode mergeEdit source target)
    (aliases : ScopedAliases code.original runtime resolved)
    (live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w → ¬ AbsorbedParam f chains w)
    (entered : EntryReadable input source f) :
    ReferenceReplay (mergeLinked (chains := chains) sourceAt sameHeader rewritten external before after entries)
      runtime := by
  intro state compared related
  exact ⟨0, state, .nil state, related.1, merge_kept_step before after entries held counted accepted fits
    edgesFit typed code aliases live entered related⟩

end Replay

/-- `f → f_A` for given chains, bindings and substituted source of a merge
plan: the program with `f_A` in place lowers and refines the source, keeping the linked edit's
replay (its state relation). -/
theorem merge_absorbed_certified {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram}
    {fi : Usize} {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (plan : MergeBlocks.Output f output count)
    {chains : Nat → List Nat} (held : Spliced f plan.preds plan.rows chains)
    (bindings : TableBindings f chains plan.table) {fs : ssa.SsaFunction} {resolved : Slice ssa.ValId}
    (applied : opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved))
    (own : opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved))
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (entered : EntryReadable input source f) :
    ∃ target : Program, CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some target ∧
      ReplayCertified runtime source target := by
  have sameHeader := (RewriteSubst.apply_subst_rows own).2.1
  let edit' := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  obtain ⟨code0, resolve0, link0⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit'.selected_locations.1
  have aliases0 := (merge_resolved_aliases code0 accepted fits edgesFit run plan runtime applied).1
  obtain ⟨body, lowered⟩ := absorbed_function_lowering held plan.predCounts sourceAt sameHeader rewritten
    code0 resolve0 link0 (fun change => (aliases0.rewrite_operand change).1)
  obtain ⟨target, after⟩ := reference_program_after_edit edit' before
    (absorbed_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  obtain ⟨code⟩ := reference_edit_code edit' before after (by
    intro first second firstAt secondAt
    rw [List.head?_eq_getElem?] at firstAt secondAt
    obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten firstAt
    have inside : 0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp firstAt).1
    change (absorbedFunction chains fs).blocks.val[0]? = some second at secondAt
    rw [atA] at secondAt
    cases Option.some.inj secondAt
    simp only [dropBlock, held.entry_kept plan.predCounts inside, Bool.false_eq_true, ite_false]
    exact same.params)
  have aliases := (merge_resolved_aliases code.original accepted fits edgesFit run plan runtime applied).1
  have resolving := (production_apply_substitution applied).1
  have live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w →
      ¬ AbsorbedParam f chains w := fun v good w rewrite =>
    merge_resolved_kept code.original accepted fits edgesFit run plan held bindings runtime resolving good rewrite
  have still (m pc : Nat) : edit'.pcLayout m pc = pc := FunctionEdit.pcLayout_all edit' rfl m pc
  have sameExternal : edit'.pcLayout.exports external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> simp [still]
  refine ⟨target, sameExternal ▸ after, ?_⟩
  exact .of (mergeLinked (chains := chains) sourceAt sameHeader rewritten external before after entries)
    (merge_replay before after entries held plan.predCounts accepted fits edgesFit
      (fun change => (aliases.rewrite_operand change).1) code aliases live entered)

/-- `merge_absorbed_certified` from the entry states. -/
theorem merge_absorbed_sound {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram}
    {fi : Usize} {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (plan : MergeBlocks.Output f output count)
    {chains : Nat → List Nat} (held : Spliced f plan.preds plan.rows chains)
    (bindings : TableBindings f chains plan.table) {fs : ssa.SsaFunction} {resolved : Slice ssa.ValId}
    (applied : opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved))
    (own : opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved))
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (entered : EntryReadable input source f) :
    ∃ target : Program, CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some target ∧
      ProgramPipelineSound runtime source target := by
  obtain ⟨target, lowered, certified⟩ := merge_absorbed_certified runtime run plan held bindings applied own rewritten sourceAt before entries accepted fits edgesFit entered
  exact ⟨target, lowered, certified.sound⟩

/-- **The in-place half of a merge.** For a splicing production run of
`merge_blocks` on a verified function of a lowered program, the program with
`f_A` in place lowers and refines the source program, given that the source
reads the arguments of the jumps it takes. -/
theorem merge_blocks_absorbed_sound {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram}
    {fi : Usize} {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (entered : EntryReadable input source f) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (target : Program),
      Spliced fs plan.preds output.blocks chains ∧
      CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some target ∧
      ProgramPipelineSound runtime source target := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, held, bindings⟩ := MergeBlocks.Output.spliced_bindings plan accepted fits
  obtain ⟨fs, resolved, applied, own, rewritten, spliced⟩ := merge_substituted_source_of plan merged held
  obtain ⟨target, after, sound⟩ := merge_absorbed_sound runtime run plan held bindings applied own rewritten
    sourceAt before entries accepted fits edgesFit entered
  exact ⟨plan, chains, fs, target, spliced, after, sound⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
