import BeamcProofs.Opt.FullPassSound.Dce.ProgramPass
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

/-- A lowered constant write has one immediate operand and one result slot. -/
def ConstantWrite (body : PrimBlock) : Prop :=
  ∃ value slot, body = ⟨.move, [.constant value], [slot], none⟩

theorem ConstantWrite.silent {body : PrimBlock} (shape : ConstantWrite body)
    (runtime : Runtime World) (state : State World) : SilentPrimitive runtime state body := by
  obtain ⟨value, slot, rfl⟩ := shape
  exact ⟨[value], [value], state.frame.regs.write slot value, rfl, rfl, rfl⟩

/-- Check the actually omitted primitive blocks in the lowered source.
The remaining premises concern the verifier, width, and link tables. -/
structure StaticInput {p q : ssa.SsaProgram} {i : Usize}
    (run : DceExecution p q i) (source : Program) : Prop where
  verified : ssa.verify.verify_code run.original = ok 0#u8
  instructionsFit : instructionCount run.original.blocks.val < 2 ^ 32
  blocksFit : run.original.blocks.val.length ≤ 2 ^ 32
  declarations : checkClosureDeclarations p q = true
  omitted : ∀ m pc body, run.edit.keepPc run.edit.referenceBase m pc = false →
    (source.blocks m)[pc]? = some (.prim body) → ConstantWrite body
  segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32
  ids : FunctionIds p
  exported : ExportArity p source run.original

theorem StaticInput.domain {p q : ssa.SsaProgram} {i : Usize} {run : DceExecution p q i}
    {source : Program} (input : StaticInput run source) : DceInputDomain run source where
  verified := input.verified
  instructionsFit := input.instructionsFit
  blocksFit := input.blocksFit
  declarations := input.declarations
  silent runtime state body _ removed located :=
    (input.omitted _ _ body removed located).silent runtime state
  segmentsFit := input.segmentsFit
  ids := input.ids
  exported := input.exported

end BeamcProofs.Opt.FullPassSound.Dce

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Dce

/-- The actual extracted DCE invocation and its arena write-back determine
the target lowering and a stage, using the checked shapes of omitted code. -/
theorem ProductionOptStage.ofDceVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {i : Usize} (run : DceExecution p q i)
    {external : Exports} {source : Program}
    (before : CoreToFullSsa.program p external = some source)
    (entries : ReferenceExternalEntries p external) (checked : StaticInput run source) :
    ∃ target, CoreToFullSsa.program q (run.edit.pcLayout.exports external) = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨target, after⟩ := run.reference_lowering before checked.blocksFit checked.declarations
  obtain ⟨code⟩ := run.selected_code before after
  let pass := Dce.programPass checked.domain before after entries code
  have applied : pass.apply source = target := Dce.programPass_apply checked.domain before after entries code
  refine ⟨target, after, ?_⟩
  rw [← applied]
  exact ProductionOptStage.ofProgramPass contract pass source

end BeamcProofs.Opt.FullPassSound
