import BeamcProofs.Opt.FullPassSound.Licm.ProgramPass
import BeamcProofs.Opt.FullPassSound.Licm.RoundHop
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

/-- Constant producers have no register operands or runtime effects. -/
inductive ConstantInstruction : ssa.SsaInstr → Prop
  | small (dst : U32) (value : I64) : ConstantInstruction (.ConstSmall dst value)
  | atom (dst value : U32) : ConstantInstruction (.ConstAtom dst value)
  | nil (dst : U32) : ConstantInstruction (.ConstNil dst)
  | literal (dst value : U32) : ConstantInstruction (.ConstLiteral dst value)
  | float (dst : U32) (bits : U64) : ConstantInstruction (.ConstFloatBits dst bits)

theorem ConstantInstruction.silent {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instruction : ssa.SsaInstr} {body : PrimBlock}
    (constant : ConstantInstruction instruction)
    (lowered : CoreToFullSsa.instr f base entry instruction link = some (.prim body))
    (runtime : Runtime World) (state : State World) : SilentHoist runtime state body := by
  cases constant <;> simp only [CoreToFullSsa.instr] at lowered
  all_goals
    repeat' first
      | rw [reference_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | split at lowered
      | cases lowered
  all_goals exact ⟨_, [_], _, rfl, rfl, rfl⟩

/-- Check only the instructions selected by this successful production round. -/
def ConstantCandidates {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx') : Prop :=
  ∀ pos ∈ round.candidates.val, ∀ block instruction,
    round.source.blocks.val[pos.1.val]? = some block →
    block.instrs.val[pos.2.val]? = some instruction → ConstantInstruction instruction

theorem ConstantCandidates.silence {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    {round : HoistRound fi p q fx fx'} (constants : ConstantCandidates round) :
    HoistRoundSilence round := by
  intro _ _ _ _ insertion _ _ runtime _ index body selected state _ _ _
  obtain ⟨position, atPosition, _, _, ⟨origin⟩⟩ := insertion.origin selected
  have shape := constants position (List.mem_of_getElem? atPosition) _ _ origin.rowAt origin.operationAt
  exact shape.silent origin.lowered runtime state

/-- Each round carries verifier and width checks and a syntactic check of
its selected instructions. -/
inductive StaticHoistRounds (fi : Usize) (p : ssa.SsaProgram) (fx : opt.facts.Facts) :
    ∀ {q fx'}, HoistRounds fi p fx q fx' → Prop where
  | start : StaticHoistRounds fi p fx .start
  | trivialPhis {a aFacts} {f out : ssa.SsaFunction}
      {prior : HoistRounds fi p fx a aFacts}
      (earlier : StaticHoistRounds fi p fx prior)
      (sourceAt : a.functions.val[fi.val]? = some f)
      (step : Extracted.TrivialPhis.Step f aFacts fi out)
      (domain : Extracted.TrivialPhis.StepDomain a fi step sourceAt) :
      StaticHoistRounds fi p fx (.trivialPhis prior sourceAt step)
  | hoist {a b aFacts bFacts} {prior : HoistRounds fi p fx a aFacts}
      (earlier : StaticHoistRounds fi p fx prior) (round : HoistRound fi a b aFacts bFacts)
      (domain : HoistRoundDomain round) (constants : ConstantCandidates round) :
      StaticHoistRounds fi p fx (.hoist prior round)

theorem StaticHoistRounds.checked {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    {rounds : HoistRounds fi p fx q fx'} (input : StaticHoistRounds fi p fx rounds) :
    CheckedHoistRounds fi p fx rounds := by
  induction input with
  | start => exact .start
  | trivialPhis _ sourceAt step domain earlier => exact .trivialPhis earlier sourceAt step domain
  | hoist _ round domain constants earlier => exact .hoist earlier round domain constants.silence

end BeamcProofs.Opt.FullPassSound.Licm

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Licm

/-- The production LICM stage, resumably: every successful round hands over its simulation, and
the rounds are chained with `ProductionOptStageR.trans`. -/
theorem ProductionOptStageR.ofLicmVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts} {count : U32}
    (executed : opt.licm.licm p fi fx = ok (count, q, fx'))
    {external : Exports} {source : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external)
    (input : StaticHoistRounds fi p fx (production_licm_rounds executed)) :
    ∃ (relocated : Exports) (target : Program),
      ReferenceExternalEntries q relocated ∧ CoreToFullSsa.program (funIndex := none) q relocated = some target ∧
      ProductionOptStageR contract source target :=
  input.checked.resumableStage before entries

/-- Lift the result of production LICM through every actual successful
constant-hoisting round, including relocation across inserted preheaders. -/
theorem ProductionOptStage.ofLicmVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts} {count : U32}
    (executed : opt.licm.licm p fi fx = ok (count, q, fx'))
    {external : Exports} {source : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external)
    (input : StaticHoistRounds fi p fx (production_licm_rounds executed)) :
    ∃ (relocated : Exports) (target : Program),
      ReferenceExternalEntries q relocated ∧ CoreToFullSsa.program (funIndex := none) q relocated = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨relocated, target, covered, lowered, stage⟩ :=
    ProductionOptStageR.ofLicmVerified (contract := contract) executed before entries input
  exact ⟨relocated, target, covered, lowered, stage.toProductionOptStage⟩

end BeamcProofs.Opt.FullPassSound
