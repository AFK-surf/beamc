import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProgramPass
import BeamcProofs.Opt.FullPassSound.Fold.ConcreteTransfers
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The source fact is unconstrained or determined by the verified
definition of its slot. -/
inductive PeepholeSlotFact (f : ssa.SsaFunction) : Nat → witness.ValFact → Prop where
  | any {index} : PeepholeSlotFact f index .Any
  | floatLiteral {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {bits : U64}
      (atRow : f.blocks.val[row]? = some block)
      (atInstruction : block.instrs.val[column]? = some (.ConstFloatBits dst bits)) :
      PeepholeSlotFact f dst.val .Float
  | floatBox {row column : Nat} {block : ssa.SsaBlock}
      {dst args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
      (atRow : f.blocks.val[row]? = some block)
      (atInstruction : block.instrs.val[column]? = some (.Prim dst .FloatBox args fail))
      {slot : ssa.ValId} (writes : dst.val = [slot]) : PeepholeSlotFact f slot.val .Float

private theorem PeepholeSlotFact.sound {program : Program} {f : ssa.SsaFunction} {base index : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
    {fact : witness.ValFact} {value : FullVal} (checked : PeepholeSlotFact f index fact)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (observed : ReferenceSlotValues code runtime fi fi.val index value) :
    FactsProofs.gamma fact (factValue value) := by
  cases checked with
  | any => trivial
  | floatLiteral atRow atInstruction =>
    rw [reference_transfer_const_float verified fits atRow atInstruction observed]
    trivial
  | @floatBox row column block dsts args fail atRow atInstruction dst writes =>
    obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
    have decoded := lowered
    simp only [CoreToFullSsa.instr, CoreToFullSsa.prim] at decoded
    obtain ⟨_, op, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj op
    obtain ⟨exit, _, same⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj same
    have compiled : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts .FloatBox args fail) code.link =
        some (.prim ⟨.floatBox, args.val.map (CoreToFullSsa.operand code.entry.params.val),
          [CoreToFullSsa.slot code.entry.params.val dst], exit⟩) := by
      simpa only [writes, List.map_singleton, CoreToFullSsa.resultRep] using lowered
    have defines : dst ∈ verifierDestinations (.Prim dsts .FloatBox args fail) := by
      simp [verifierDestinations, writes]
    obtain ⟨_, _, _, _, consumed, _, _, _, _, _, _, evaluated⟩ :=
      reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction defines compiled rfl observed
    cases consumed with
    | nil => cases evaluated
    | cons first rest =>
      cases rest with
      | nil =>
        cases first <;> try solve | cases evaluated
        case f64 bits => cases evaluated; trivial
      | cons second rest => cases first <;> cases evaluated

private theorem PeepholeSlotFact.boxed {program : Program} {f : ssa.SsaFunction} {base index : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
    {fact : witness.ValFact} {value : FullVal} (checked : PeepholeSlotFact f index fact)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (hne : fact ≠ .Any) (hterm : f.val_types.val[index]? = some .Term)
    (observed : ReferenceSlotValues code runtime fi fi.val index value) :
    (∀ b, value ≠ .f64 b) ∧ (∀ n, value ≠ .i64 n) := by
  cases checked with
  | any => exact (hne rfl).elim
  | @floatLiteral r c blk dst bits atR atI =>
    obtain ⟨actual, _, lowered⟩ := code.instruction_at atR atI
    have compiled : CoreToFullSsa.instr f base code.entry.params.val
        (.ConstFloatBits dst bits) code.link = some (.prim
          ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))],
            [CoreToFullSsa.slot code.entry.params.val dst], none⟩) := by
      rcases CoreToFullSsa.instr_floatBits_shape lowered with ⟨_, rfl⟩ | ⟨hf64, _⟩
      · exact lowered
      · rw [hterm] at hf64; cases hf64
    have hval := reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified)
      fits atR atI List.mem_cons_self compiled observed
    rw [hval]
    exact And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
  | @floatBox r c blk dsts args fail atR atI dst writes =>
    obtain ⟨actual, _, lowered⟩ := code.instruction_at atR atI
    have decoded := lowered
    simp only [CoreToFullSsa.instr, CoreToFullSsa.prim] at decoded
    obtain ⟨_, op, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj op
    obtain ⟨exit, _, same⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj same
    have compiled : CoreToFullSsa.instr f base code.entry.params.val
        (.Prim dsts .FloatBox args fail) code.link =
        some (.prim ⟨.floatBox, args.val.map (CoreToFullSsa.operand code.entry.params.val),
          [CoreToFullSsa.slot code.entry.params.val dst], exit⟩) := by
      simpa only [writes, List.map_singleton, CoreToFullSsa.resultRep] using lowered
    have defines : dst ∈ verifierDestinations (.Prim dsts .FloatBox args fail) := by
      simp [verifierDestinations, writes]
    obtain ⟨_, _, _, _, consumed, _, _, _, _, _, _, evaluated⟩ :=
      reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified)
        fits atR atI defines compiled rfl observed
    cases consumed with
    | nil => cases evaluated
    | cons first rest =>
      cases rest with
      | nil =>
        cases first <;> try solve | cases evaluated
        case f64 bits =>
          cases evaluated
          exact And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
      | cons second rest => cases first <;> cases evaluated

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}

/-- Check the operand and result representations of floating-point
conversions in the selected function. -/
def PeepholeFloatOpcodeWf (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim dsts .FloatBox args _ =>
    (∀ dst ∈ dsts.val, f.val_types.val[dst.val]? = some .Term) ∧
    ∀ arg ∈ args.val, f.val_types.val[arg.val]? = some .F64
  | .Prim dsts .FloatUnbox args _ =>
    (∀ dst ∈ dsts.val, f.val_types.val[dst.val]? = some .F64) ∧
    ∀ arg ∈ args.val, f.val_types.val[arg.val]? = some .Term
  | .Prim dsts .FloatFromTerm _ _ =>
    ∀ dst ∈ dsts.val, f.val_types.val[dst.val]? = some .F64
  | _ => True

def PeepholeFloatFunctionWf (f : ssa.SsaFunction) : Prop :=
  ∀ {row position : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr},
    f.blocks.val[row]? = some block → block.instrs.val[position]? = some opcode →
    PeepholeFloatOpcodeWf f opcode

private def genericPrim : ssa.SsaInstr → Prop
  | .Prim .. => True
  | _ => False

private theorem PeepholeFloatAliasSlots.of_wf {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports} {linked : LinkedPeephole run coordinates source target external}
    (sourceWf : PeepholeFloatFunctionWf run.original) (targetWf : PeepholeFloatFunctionWf run.updated) :
    PeepholeFloatAliasSlots linked := by
  constructor
  · intro row block column opcode start cursor dst rep type atRow atOpcode _ _ selected generic typed
    have wf := sourceWf atRow atOpcode
    cases selected
    case box => cases generic
    case unbox => cases generic
    case' projection kind src _ _ _ _ _ _ _ =>
      have other : ¬ genericPrim (kind.instruction dst src) := by cases kind <;> exact id
      exact (other generic).elim
    case' float conversion dsts _ _ _ _ singleton _ _ _ =>
      have member : dst ∈ dsts.val := singleton.symm ▸ List.mem_cons_self
      cases conversion <;> cases Option.some.inj typed
      · exact wf.1 _ member
      · exact wf.1 _ member
      · exact wf _ member
  · intro _ _ _ emitted opcode _ payload _ type atRow atOpcode recorded reads _ maps generic typed
    have wf := targetWf atRow atOpcode
    have sourceRead : payload ∈ verifierInstructionUses emitted := by
      cases recorded <;>
        simp_all only [OriginReadsRegister, verifierInstructionUses, List.mem_cons, List.not_mem_nil, or_false]
    have member : replacementId run.resolved payload ∈ verifierInstructionUses opcode := by
      rw [verifier_reads_substitution maps]
      exact List.mem_map_of_mem sourceRead
    cases opcode <;> try solve | cases generic
    case Prim dsts op args fail =>
      cases op <;> try solve | change (none : Option ssa.ValType) = some type at typed; cases typed
      case FloatBox =>
        cases Option.some.inj typed
        exact wf.2 _ member
      case FloatUnbox =>
        cases Option.some.inj typed
        exact wf.2 _ member

/-- Static checks for the selected function of a recorded Peephole run. -/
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
  sourceFloatTypes : PeepholeFloatFunctionWf run.original
  targetFloatTypes : PeepholeFloatFunctionWf run.updated
  integerLiteral : IntegerLiteralWf run.original
  ranges : FactRowsWellFormed initial.vals
  table : PeepholeFactRowMatches run.original initial fi
  values : ∀ {row : alloc.vec.Vec witness.ValFact} {column : Nat} {fact : witness.ValFact},
    initial.vals.val[fi.val]? = some row → row.val[column]? = some fact →
    PeepholeSlotFact run.original column fact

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
  floatAliasSlots := .of_wf input.sourceFloatTypes input.targetFloatTypes
  integerLiteral := input.integerLiteral
  floatLiteralTypes := by
    intro _ _ _ _ _ _ _ dst _ atRow atOpcode conversion writes _
    rcases conversion with rfl | rfl
    · exact (input.sourceFloatTypes atRow atOpcode).1 dst (writes.symm ▸ List.mem_cons_self)
    · exact input.sourceFloatTypes atRow atOpcode dst (writes.symm ▸ List.mem_cons_self)
  floatFailElideBoxed := fun atRow atFact hne hterm observed =>
    (input.values atRow atFact).boxed input.verified input.codeFit hne hterm observed
  sourceFacts := {
    values := by
      intro _ _ _ _ _ atRow atFact observed
      rw [observed.1] at atRow
      exact (input.values atRow atFact).sound (fi := fi) input.verified input.codeFit
        ⟨rfl, observed.2⟩
    ranges := input.ranges
    table := input.table }

end BeamcProofs.Opt.FullPassSound.Fold

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Fold

/-- Link both ends of an actual production Peephole execution and derive
its replay directly from the checked SSA and fact tables. -/
theorem ProductionOptStageR.ofPeepholeVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next) (coordinates : PeepholeCoordinates run)
    {source target : Program} {external : Exports}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q (coordinates.layout.exports external) = some target)
    (entries : ReferenceExternalEntries p external)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (checked : PeepholeStaticInput run) : ProductionOptStageR contract source target := by
  obtain ⟨linked⟩ := linked_peephole coordinates before after entries declarations
  exact ⟨⟨fun runtime _ => linked.soundUnder (checked.replay linked runtime)⟩,
    fun {_} runtime _ _ call process {_ _} valid ht hs =>
      fun _ => ⟨Top.ResumableHop.ofStuttering (checked.replay linked runtime).simulation
        ((checked.replay linked runtime).simulation_initial call process valid ht hs)
        (fun related stuck => by
          obtain ⟨n, trace, s', path, sourceStuck⟩ :=
            (checked.replay linked runtime).simulation_stuck related stuck
          exact ⟨n, trace, s', path.resume, sourceStuck⟩)⟩⟩

theorem ProductionOptStage.ofPeepholeVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next) (coordinates : PeepholeCoordinates run)
    {source target : Program} {external : Exports}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q (coordinates.layout.exports external) = some target)
    (entries : ReferenceExternalEntries p external)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (checked : PeepholeStaticInput run) : ProductionOptStage contract source target :=
  (ProductionOptStageR.ofPeepholeVerified run coordinates before after entries declarations checked).toProductionOptStage

end BeamcProofs.Opt.FullPassSound
