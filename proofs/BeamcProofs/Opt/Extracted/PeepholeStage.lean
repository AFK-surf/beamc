import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProgramPass
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

set_option Elab.async false
set_option maxHeartbeats 3000000

/-- This fragment uses dedicated SSA instructions rather than generic primitives. -/
def NoGenericPrimitives (f : ssa.SsaFunction) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts op args fail},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.Prim dsts op args fail) → False

private theorem float_alias_slots_of_no_generic_primitives
    {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports} {linked : LinkedPeephole run coordinates source target external}
    (before : NoGenericPrimitives run.original) (after : NoGenericPrimitives run.updated) :
    PeepholeFloatAliasSlots linked := by
  constructor
  · intro _ block _ opcode _ _ _ _ _ atRow atOpcode _ _ _ generic _
    cases opcode
    all_goals first | exact (before (block := block) atRow atOpcode).elim | cases generic
  · intro _ block _ _ opcode _ _ _ _ atRow atOpcode _ _ _ _ generic _
    cases opcode
    all_goals first | exact (after (block := block) atRow atOpcode).elim | cases generic

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}

/-- Static checks for a Peephole invocation on the non-generic fragment.
Only facts in the selected function's row need to be unconstrained. -/
structure PeepholeStaticInput (run : PeepholeExecution input output fi initial final) : Prop where
  verified : ssa.verify.verify_code run.original = ok 0#u8
  codeFit : instructionCount run.original.blocks.val < 2 ^ 32
  edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32
  targetVerified : ssa.verify.verify_code run.updated = ok 0#u8
  targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32
  targetEdgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32
  tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32
  rowsFit : run.original.blocks.val.length < 2 ^ 32
  sourceAliasWf : PeepholeAliasFunctionWf run.original
  targetAliasWf : PeepholeAliasFunctionWf run.updated
  sourcePrims : NoGenericPrimitives run.original
  targetPrims : NoGenericPrimitives run.updated
  integerLiteral : IntegerLiteralWf run.original
  ranges : FactRowsWellFormed initial.vals
  table : PeepholeFactRowMatches run.original initial fi
  any : ∀ {row : alloc.vec.Vec witness.ValFact} {column : Nat} {fact : witness.ValFact}, initial.vals.val[fi.val]? = some row → row.val[column]? = some fact → fact = .Any

theorem PeepholeStaticInput.replay {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports} (input : PeepholeStaticInput run)
    (linked : LinkedPeephole run coordinates source target external) (runtime : Runtime World) :
    PeepholeReplay linked runtime where
  verified := input.verified
  codeFit := input.codeFit
  edgesFit := input.edgesFit
  targetVerified := input.targetVerified
  targetCodeFit := input.targetCodeFit
  targetEdgesFit := input.targetEdgesFit
  tableFit := input.tableFit
  rowsFit := input.rowsFit
  sourceAliasWf := input.sourceAliasWf
  targetAliasWf := input.targetAliasWf
  floatAliasSlots := float_alias_slots_of_no_generic_primitives input.sourcePrims input.targetPrims
  integerLiteral := input.integerLiteral
  floatLiteralTypes := by
    intro _ _ _ _ _ _ _ _ _ atRow atOpcode _ _ _
    exact (input.sourcePrims atRow atOpcode).elim
  sourceFacts := {
    values := by
      intro f _ _ _ _ atRow atFact observed
      rw [observed.1] at atRow
      rw [input.any atRow atFact]
      trivial
    ranges := input.ranges
    table := input.table }

end BeamcProofs.Opt.FullPassSound.Fold

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Fold

/-- Link both ends of an actual production Peephole execution and derive
its replay directly from the checked SSA and fact tables. -/
theorem ProductionOptStage.ofPeepholeVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next) (coordinates : PeepholeCoordinates run)
    {source target : Program} {external : Exports}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q (coordinates.layout.exports external) = some target)
    (entries : ReferenceExternalEntries p external)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (checked : PeepholeStaticInput run) : ProductionOptStage contract source target := by
  obtain ⟨linked⟩ := linked_peephole coordinates before after entries declarations
  exact ⟨fun runtime _ => linked.soundUnder (checked.replay linked runtime)⟩

end BeamcProofs.Opt.FullPassSound
