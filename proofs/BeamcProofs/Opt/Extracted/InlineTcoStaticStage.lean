import BeamcProofs.Opt.Extracted.InlineTcoExecution
import BeamcProofs.Opt.Extracted.TcoDriver
import BeamcProofs.Opt.Extracted.BsmVerifiedStatic
import BeamcProofs.Opt.Extracted.CleanupStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.InlineTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn
open Pipeline (replaceFunction)

/-- Source checks for the function at any slot selected by the TCO sweep. -/
structure TailChecks (p : ssa.SsaProgram) (fi : Usize) : Prop where
  verified : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8
  instructionsFit : ∀ f, p.functions.val[fi.val]? = some f →
    (f.blocks.val.map (fun row => row.instrs.val.length)).sum < 2 ^ 32
  ids : FunctionIds p
  arity : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length
  valuesFit : ∀ f entry, p.functions.val[fi.val]? = some f → f.blocks.val[0]? = some entry →
    f.val_types.val.length + entry.params.val.length ≤ U32.max
  boxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed

structure HoistChecks (p : ssa.SsaProgram) (fi : Usize) (f g : ssa.SsaFunction) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  instructionsFit : (f.blocks.val.map (fun row => row.instrs.val.length)).sum < 2 ^ 32
  unique : Bsm.SsaUniqueDef f
  startTypes : ∀ (b : Nat) (row : ssa.SsaBlock) (j : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
    f.blocks.val[b]? = some row →
    row.instrs.val[j]? = some (.Prim dsts .BsStartMatch args (some fail)) →
    dsts.val[0]? = some res → args.val[0]? = some param →
    f.val_types.val[res.val]? = some .Term ∧ f.val_types.val[param.val]? = some .Term
  nonDefsFit : ∀ (b : Nat) (row : ssa.SsaBlock), f.blocks.val[b]? = some row →
    (row.instrs.val.filter (fun instr => (Bsm.allInstrDests instr).isEmpty)).length + 2 ≤ 2 ^ 31
  room : Bsm.HoistRoom g
  ids : FunctionIds p
  arity : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → a = f.param_types.val.length

structure RowChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) (external : Exports) where
  convertedCode : Program
  hoistedCode : Program
  resultCode : Program
  convertedLowered : CoreToFullSsa.program row.converted external = some convertedCode
  hoistedLowered :
    CoreToFullSsa.program (replaceFunction row.converted fi row.hoisted) external = some hoistedCode
  resultLowered : CoreToFullSsa.program q external = some resultCode
  tail : p ≠ row.converted → TailChecks p fi
  hoist : row.beforeHoist ≠ row.hoisted → HoistChecks row.converted fi row.beforeHoist row.hoisted
  cleanup : row.hoisted ≠ row.resultFunction →
    ∀ phases : Cleanup.Execution row.hoisted row.resultFunction,
      Cleanup.StaticInput (replaceFunction row.converted fi row.hoisted) fi phases external hoistedCode

/-- Static checks refer to a slot the production sweep actually visits and a
row unpacked from that invocation's result. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {before : opt.OptRun} {fi : Usize} {p : ssa.SsaProgram}
    {facts : opt.facts.Facts} {stats : opt.OptStats},
    History initial before fi →
    fi.val < before.p.functions.val.length →
    opt.tco_one before.p before.fx fi before.st = ok (p, facts, stats) →
    ∀ row : Row before.p p fi before.fx facts, Nonempty (RowChecks row external)

private theorem same_lowering {contract : ProgramPassContract} {p : ssa.SsaProgram}
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program p external = some target) :
    ProductionOptStage contract source target :=
  .ofIdentity contract (Option.some.inj (before.symm.trans after))

private theorem row_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {external : Exports} {source : Program}
    (row : Row p q fi facts next) (checks : RowChecks row external)
    (before : CoreToFullSsa.program p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source checks.resultCode := by
  have tail : ProductionOptStage contract source checks.convertedCode := by
    by_cases same : p = row.converted
    · exact same_lowering (same ▸ before) checks.convertedLowered
    · have domain := checks.tail same
      exact .ofNativeTcoVerified row.tco before checks.convertedLowered domain.verified
        domain.instructionsFit domain.ids domain.arity (fun f _ => outside f.mod_atom.val) domain.valuesFit
        (fun f _ selected entry => verified_entry_nodup (domain.verified f selected)
          (domain.instructionsFit f selected) (by rwa [List.head?_eq_getElem?]))
        domain.boxed
  have hoist : ProductionOptStage contract checks.convertedCode checks.hoistedCode := by
    by_cases same : row.beforeHoist = row.hoisted
    · have sameProgram : replaceFunction row.converted fi row.hoisted = row.converted := by
        rw [← same, Cleanup.replace_self row.selected]
      exact same_lowering (sameProgram.symm ▸ checks.convertedLowered) checks.hoistedLowered
    · have domain := checks.hoist same
      exact .ofBsmVerifiedStatic row.selected row.hoist checks.convertedLowered checks.hoistedLowered
        domain.verified domain.instructionsFit domain.unique domain.startTypes domain.nonDefsFit
        domain.room domain.ids domain.arity (outside row.beforeHoist.mod_atom.val)
  have cleanup : ProductionOptStage contract checks.hoistedCode checks.resultCode := by
    by_cases same : row.hoisted = row.resultFunction
    · have sameProgram := row.output.trans (congrArg (replaceFunction row.converted fi) same.symm)
      exact same_lowering checks.hoistedLowered (sameProgram ▸ checks.resultLowered)
    · rcases row.cleanup with ⟨_, executed⟩ | ⟨_, notRun⟩
      · refine .ofCleanupStatic executed (Cleanup.replace_selected row.selected _) checks.hoistedLowered
          ?_ outside (checks.cleanup same)
        rw [Cleanup.replace_twice, ← row.output]
        exact checks.resultLowered
      · exact (same notRun.symm).elim
  exact ⟨fun runtime valid => (tail.sound runtime valid).trans
    ((hoist.sound runtime valid).trans (cleanup.sound runtime valid))⟩

theorem history_stage {contract : ProgramPassContract}
    {initial last : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    (history : History initial last fi)
    (before : CoreToFullSsa.program initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program last.p external = some code ∧ ProductionOptStage contract source code := by
  induction history with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | step prior inBounds actual _ ih =>
    obtain ⟨middle, lowered, earlier⟩ := ih
    obtain ⟨row⟩ := row_of_run actual
    obtain ⟨checks⟩ := checked prior inBounds actual row
    have next := row_stage (contract := contract) row checks lowered outside
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (next.sound runtime valid)⟩⟩

end BeamcProofs.Opt.Extracted.InlineTco

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Certify the actual combined driver when there are no planned inline sites.
The production loop may rewrite any number of functions via TCO, BSM hoisting
and conditional cleanup. Its epilogue changes only optimizer metadata. -/
theorem ProductionOptStage.ofOptInlineTcoStatic {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (run : opt.opt_inline_tco initial = ok out)
    (noKeys : initial.keys.val = [])
    (before : CoreToFullSsa.program initial.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : InlineTco.StaticInput initial external) :
    ProductionOptStage contract source target := by
  obtain ⟨last, _, history, same⟩ := InlineTco.history_of_run noKeys run
  obtain ⟨code, lowered, stage⟩ := InlineTco.history_stage (contract := contract) history before outside checked
  rw [same, after] at lowered
  cases Option.some.inj lowered
  exact stage

end BeamcProofs.Opt.FullPassSound
