import BeamcProofs.Opt.Extracted.SinkLiteralInputs
import BeamcProofs.Opt.Extracted.FactStaticReplay
import BeamcProofs.Opt.FullPassSound.Fold.ProgramPass
import BeamcProofs.Opt.FullPassSound.Gvn.ReplayHop

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

/-- The selected function's instructions materialize only literal integer
boxes. Control flow may jump between any number of blocks. -/
inductive LiteralFoldInstruction (f : ssa.SsaFunction) : ssa.SsaInstr → Prop where
  | constant (dst : ssa.ValId) (value : I64) : LiteralFoldInstruction f (.ConstSmall dst value)
  | box (dst src : ssa.ValId) (typed : f.val_types.val[dst.val]? = some .Term) :
      LiteralFoldInstruction f (.BoxI64 dst src)

structure LiteralFoldInput (f : ssa.SsaFunction) : Prop where
  instructions : ∀ {row column : Nat} {block : ssa.SsaBlock} {instr : ssa.SsaInstr},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some instr → LiteralFoldInstruction f instr
  noBranch : ∀ {row : Nat} {block : ssa.SsaBlock} {cond yes no ys ns},
    f.blocks.val[row]? = some block → block.term ≠ .Branch cond yes ys no ns
  boxes : SinkLayout.LiteralBoxInputs f
  literalsFit : EncodableSmallLiterals f
  orderFit : ∀ cfg, opt.cfg.build f = ok cfg → cfg.rpo.val.length < 2 ^ 32

private theorem LiteralFoldInstruction.not_arithmetic {f : ssa.SsaFunction}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {exit : Option ssa.BlockId}
    (literal : LiteralFoldInstruction f (arithmeticInstruction op dst lhs rhs exit)) : False := by
  cases op <;> cases literal

private theorem LiteralFoldInput.localChecks
    {p q : ssa.SsaProgram} {fi : Usize} {facts final : opt.facts.Facts}
    {source target : Program} {useExec : Bool} {run : FoldExecution p q fi facts final useExec}
    (linked : LinkedFold run source target) (literal : LiteralFoldInput linked.edit.original)
    (runtime : Runtime World) (verified : ssa.verify.verify_code linked.edit.original = ok 0#u8)
    (codeFit : instructionCount linked.edit.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments linked.edit.original = ok graph →
      graph.slist.val.length < 2 ^ 32) : FoldReplayLocalChecks linked runtime where
  boxedArithmeticOperands := by
    intro _ _ _ _ _ _ old _ _ _ _ _ _ _ _ _ _ _ atRow atInstruction _ arithmetic _ _ _
    rw [arithmetic] at atInstruction
    exact ((literal.instructions atRow atInstruction).not_arithmetic).elim
  rawMaterialization := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ atRow atInstruction _ _ _ _ _ _
    exact ((literal.instructions atRow atInstruction).not_arithmetic).elim
  otherMaterialization := by
    intro state initial args row column block old new dst fact reachable walk pc atRow atInstruction
      changed defined stored constant other
    cases literal.instructions atRow atInstruction with
    | constant id value => cases defined
    | box boxDst src typed =>
      have sameDst : boxDst = dst := Option.some.inj defined
      subst dst
      have reads := SinkLayout.LiteralBoxInputs.readable literal.boxes linked.edit.sourceAt linked.linked.sourceTranslation
        linked.linked.externalEntries (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit runtime
      change SinkLayout.BoxReadable runtime source linked.edit.original linked.edit.referenceBase
        (SinkLayout.entryParams linked.edit.original) (CoreToFullSsa.programLink (funIndex := none) p) at reads
      rw [← SinkLayout.code_entry_params linked.code.original] at reads
      have point : state.frame.point =
          ⟨linked.edit.original.mod_atom.val, blockPc linked.edit.original linked.edit.referenceBase row.val + column⟩ := by
        have moduleAt : state.frame.point.modAtom = linked.edit.original.mod_atom.val :=
          walk.run.functionRun.inModule
        calc
          state.frame.point = ⟨state.frame.point.modAtom, state.frame.point.pc⟩ := rfl
          _ = _ := by rw [moduleAt, pc]
      obtain ⟨inputs, output, inputReads, boxed⟩ := reads state reachable row.val block column (.BoxI64 boxDst src)
        boxDst .boxI64 atRow atInstruction (.box boxDst src) point rfl
      cases boxed with
      | integer raw =>
        simp only [SinkLayout.movedOperands, List.map_cons, List.map_nil, List.mapM_cons,
          List.mapM_nil, Option.bind_eq_bind, Option.pure_def] at inputReads
        obtain ⟨value, read, equal⟩ := Option.bind_eq_some_iff.mp inputReads
        cases Option.some.inj equal
        exact .box typed read
  verified := verified
  rowFit := (BeamcProofs.Ssa.verify_code_blocks_bound verified).le
  codeFit := codeFit
  edgesFit := edgesFit
  rawConditions := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ reachable walk atRow _ _ _ branch
    exact ((literal.noBranch atRow) branch).elim

theorem LiteralFoldInput.replay_with_bitmap
    {p q : ssa.SsaProgram} {fi : Usize} {w : Slice witness.FuncFactsWitness}
    {facts final : opt.facts.Facts} {source target : Program} {useExec : Bool}
    {run : FoldExecution p q fi facts final useExec}
    (linked : LinkedFold run source target) (literal : LiteralFoldInput linked.edit.original)
    (checked : opt.facts.check p w = ok facts) (structural : opt.wf.check_program p = ok (.Ok ()))
    (bounds : FactReadScope.IndexBounds p) (shapes : FoldEntryShapes p)
    (static : UnboxScalar.StaticReplayProgram p) (ranges : FactsWellFormed facts)
    (closed : FoldExternalEntries p linked.linked.external)
    (activeRows : useExec = false ∨ ∀ row : Usize, row.val < run.original.blocks.val.length →
      execContains facts fi row true)
    (runtime : Runtime World) (notApply : CalleesNotApply runtime p) : FoldReplayFacts linked runtime := by
  have stored := linked.edit.sourceAt
  have fn := static.functions stored
  have codeFit := bounds.instructions _ (List.mem_of_getElem? stored)
  have rowsFit := BeamcProofs.Ssa.verify_code_blocks_bound fn.verified
  have checks := static.runtimeInputs (w := w) (facts := facts) (program := source) runtime notApply
  have localChecks := literal.localChecks linked runtime fn.verified codeFit fn.edgesFit
  obtain ⟨checker, _, _, _, _, _, _, stack⟩ :=
    FactSoundness.runtime_stack_sound bounds structural checked linked.linked.sourceTranslation closed checks
  have active {state} (reachable : ProgramReachable runtime source state) :
      Nonempty (InstalledActivation p checker.facts runtime source state) := by
    obtain ⟨execution⟩ := stack reachable
    exact ⟨execution.active⟩
  obtain ⟨returned, known⟩ := FactSoundness.runtime_program_facts bounds structural checked
    linked.linked.sourceTranslation closed checks stored linked.edit.selected_locations.1
    linked.code.originalResolve linked.code.originalLink
  have input : FoldReplayInput linked runtime := {
    externalEntries := closed
    checks := ⟨localChecks, activeRows.elim linked.live_without_pruning linked.live_of_full_bitmap⟩
    readsDefined := ReferenceReadsDefined.of_installed linked.edit.selected_locations.1
      linked.code.originalResolve linked.code.originalLink shapes rowsFit active
    rowsFit
    orderFit := literal.orderFit
    transfers := checks.transfers stored
    float := by
      intro row block start cursor args dsts fail table atRow _ _ atInstruction _
      exact ((fn.noFloatTest atRow) atInstruction).elim
    returned
    known
    ranges
    smallLiterals := literal.literalsFit
    unknownOnOverflow := by
      intro _ _ _ _ site op dst lhs rhs _ _ _ _ _ atInstruction
      exact ((literal.instructions site.atRow atInstruction).not_arithmetic).elim }
  exact input.facts (checks.builtins stored)

theorem LiteralFoldInput.replay
    {p q : ssa.SsaProgram} {fi : Usize} {w : Slice witness.FuncFactsWitness}
    {facts final : opt.facts.Facts} {source target : Program}
    {run : FoldExecution p q fi facts final false}
    (linked : LinkedFold run source target) (literal : LiteralFoldInput linked.edit.original)
    (checked : opt.facts.check p w = ok facts) (structural : opt.wf.check_program p = ok (.Ok ()))
    (bounds : FactReadScope.IndexBounds p) (shapes : FoldEntryShapes p)
    (static : UnboxScalar.StaticReplayProgram p) (ranges : FactsWellFormed facts)
    (closed : FoldExternalEntries p linked.linked.external)
    (runtime : Runtime World) (notApply : CalleesNotApply runtime p) : FoldReplayFacts linked runtime :=
  literal.replay_with_bitmap linked checked structural bounds shapes static ranges closed (.inl rfl) runtime notApply

end BeamcProofs.Opt.FullPassSound.Fold

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted Gvn Fold

/-- The real Fold scan and its two lowerings determine the linked program
pass. A static literal-box domain supplies the materializer's only reads. -/
theorem ProductionOptStageR.ofFoldLiteralInputsWithBitmap {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {w : Slice witness.FuncFactsWitness} {facts final : opt.facts.Facts}
    {external : Exports} {source target : Program} {useExec : Bool}
    (run : opt.fold.fold_function p fi facts useExec = ok (q, final))
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (externalOutside : ∀ m n arity pc, external m n arity ≠ .function pc)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (checked : opt.facts.check p w = ok facts) (structural : opt.wf.check_program p = ok (.Ok ()))
    (bounds : FactReadScope.IndexBounds p) (shapes : FoldEntryShapes p)
    (static : UnboxScalar.StaticReplayProgram p) (ranges : FactsWellFormed facts)
    (literal : LiteralFoldInput f)
    (callees : ContractCalleesNotApply contract p)
    (activeRows : useExec = false ∨ ∀ row : Usize, row.val < f.blocks.val.length →
      execContains facts fi row true) : ProductionOptStageR contract source target := by
  obtain ⟨actual⟩ := fold_execution run
  obtain ⟨edit, original, shape⟩ := actual.function_edit
  have exportsFixed (layout : PcLayout) : layout.exports external = external := by
    funext m n arity
    unfold PcLayout.exports
    cases found : external m n arity with
    | function pc => exact (externalOutside m n arity pc found).elim
    | _ => rfl
  have translated : CoreToFullSsa.program (funIndex := none) q (edit.pcLayout.exports external) = some target := by
    rw [exportsFixed]
    exact after
  have entries : ReferenceExternalEntries p external := fun m n a pc atExternal =>
    (externalOutside m n a pc atExternal).elim
  obtain ⟨placed⟩ := linked_fold original shape before translated entries declarations
  have afterPlaced : CoreToFullSsa.program (funIndex := none) q (placed.edit.pcLayout.exports external) = some target := by
    rw [exportsFixed]
    exact after
  let linked : LinkedFold actual source target := { placed with linked := {
    placed.linked with
      external
      sourceTranslation := before
      targetTranslation := afterPlaced
      externalEntries := entries } }
  have atLinked : f = linked.edit.original := Option.some.inj (selected.symm.trans linked.edit.sourceAt)
  have closed : FoldExternalEntries p linked.linked.external :=
    fun m n a pc atExternal => (externalOutside m n a pc atExternal).elim
  have allRows : useExec = false ∨ ∀ row : Usize, row.val < actual.original.blocks.val.length →
      execContains facts fi row true := by
    simpa only [atLinked, linked.original] using activeRows
  exact .ofReplay fun runtime valid =>
    .of linked.linked (linked.replay_of_rules
      ((atLinked ▸ literal).replay_with_bitmap linked checked structural bounds shapes static ranges
        closed allRows runtime (callees runtime valid)).rules)

theorem ProductionOptStage.ofFoldLiteralInputsWithBitmap {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {w : Slice witness.FuncFactsWitness} {facts final : opt.facts.Facts}
    {external : Exports} {source target : Program} {useExec : Bool}
    (run : opt.fold.fold_function p fi facts useExec = ok (q, final))
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (externalOutside : ∀ m n arity pc, external m n arity ≠ .function pc)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (checked : opt.facts.check p w = ok facts) (structural : opt.wf.check_program p = ok (.Ok ()))
    (bounds : FactReadScope.IndexBounds p) (shapes : FoldEntryShapes p)
    (static : UnboxScalar.StaticReplayProgram p) (ranges : FactsWellFormed facts)
    (literal : LiteralFoldInput f)
    (callees : ContractCalleesNotApply contract p)
    (activeRows : useExec = false ∨ ∀ row : Usize, row.val < f.blocks.val.length →
      execContains facts fi row true) : ProductionOptStage contract source target :=
  (ProductionOptStageR.ofFoldLiteralInputsWithBitmap run selected before after externalOutside declarations
    checked structural bounds shapes static ranges literal callees activeRows).toProductionOptStage

theorem ProductionOptStage.ofFoldLiteralInputs {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {w : Slice witness.FuncFactsWitness} {facts final : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (run : opt.fold.fold_function p fi facts false = ok (q, final))
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (externalOutside : ∀ m n arity pc, external m n arity ≠ .function pc)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (checked : opt.facts.check p w = ok facts) (structural : opt.wf.check_program p = ok (.Ok ()))
    (bounds : FactReadScope.IndexBounds p) (shapes : FoldEntryShapes p)
    (static : UnboxScalar.StaticReplayProgram p) (ranges : FactsWellFormed facts)
    (literal : LiteralFoldInput f)
    (callees : ContractCalleesNotApply contract p) : ProductionOptStage contract source target :=
  .ofFoldLiteralInputsWithBitmap run selected before after externalOutside declarations checked structural
    bounds shapes static ranges literal callees (.inl rfl)

end BeamcProofs.Opt.FullPassSound
