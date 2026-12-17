import BeamcProofs.Opt.Extracted.PipelineDriver
import BeamcProofs.Opt.Extracted.PipelineDriverFold
import BeamcProofs.Opt.Extracted.PipelineDriverInline
import BeamcProofs.Opt.Extracted.PipelineDriverScalarSites
import BeamcProofs.Opt.Extracted.PipelineSroa
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open FullPassSound.Fold (FoldExecution)
open FullPassSound.Gvn (ReferenceFunctionCode linked_reference_function)

/-- An actual function in an accepted specialization, with the code and
entry arity obtained from the installed program and its checkers. -/
structure DualAbiDriverFunction (p : ssa.SsaProgram) (i : Usize) (f : ssa.SsaFunction)
    (program : Program) where
  base : Nat
  code : ReferenceFunctionCode program f base
  link : code.link = CoreToFullSsa.programLink (funIndex := none) p
  entryArity : code.entry.params.val.length = f.param_types.val.length
  checks : WellFormed.FunctionChecks p i f
  verified : ssa.verify.verify_code f = ok 0#u8

private theorem checked_abi_function {p : ssa.SsaProgram} {i : Usize} {f : ssa.SsaFunction}
    {external : Exports} {program : Program} (lowered : CoreToFullSsa.program (funIndex := none) p external = some program)
    (stored : p.functions.val[i.val]? = some f)
    (facts : WellFormed.FunctionChecks p i f ∧ ssa.verify.verify_code f = ok 0#u8) :
    Nonempty (DualAbiDriverFunction p i f program) := by
  obtain ⟨base, code, _, link⟩ := linked_reference_function lowered (List.mem_of_getElem? stored)
  obtain ⟨entry, found, arity, _⟩ := facts.1.entry
  have atHead : f.blocks.val.head? = some entry := by
    rw [List.head?_eq_getElem?]
    exact found
  have same : code.entry = entry := Option.some.inj (code.entryRead.symm.trans atHead)
  exact ⟨⟨base, code, link, same.symm ▸ arity, facts.1, facts.2⟩⟩

/-- Supply accepted programs and relate live states. The driver chooses
and checks the source, installed wrapper, and installed worker. -/
structure DualAbiDriverInputs {World : Type} (ctx : DriverProjection World) (runtime : Runtime World)
    {p q : ssa.SsaProgram} {i worker : Usize} {ps rs : Slice ssa.ValType}
    (edit : DualAbi.Specialized p q i worker ps rs) where
  sourceLowered : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p)
  targetLowered : CoreToFullSsa.program (funIndex := none) q (ctx.external q) = some (ctx.program q)
  sourceWellFormed : opt.wf.check_program p = ok (.Ok ())
  targetWellFormed : opt.wf.check_program q = ok (.Ok ())
  sourceVerified : opt.verify_all p = ok true
  targetVerified : opt.verify_all q = ok true
  relate : DualAbiDriverFunction p i edit.original (ctx.program p) →
    DualAbiDriverFunction q i edit.wrapper (ctx.program q) →
    DualAbiDriverFunction q worker edit.worker (ctx.program q) →
    Nonempty (DualAbi.Linked runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q))

private theorem DualAbiDriverInputs.linked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i worker : Usize} {ps rs : Slice ssa.ValType}
    {edit : DualAbi.Specialized p q i worker ps rs} (inputs : DualAbiDriverInputs ctx runtime edit) :
    Nonempty (DualAbi.Linked runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q)) := by
  obtain ⟨originalChecks, wrapperChecks, workerChecks⟩ := dualabi_function_checks edit
    inputs.sourceWellFormed inputs.targetWellFormed inputs.sourceVerified inputs.targetVerified
  obtain ⟨original⟩ := checked_abi_function inputs.sourceLowered edit.originalAt originalChecks
  obtain ⟨wrapper⟩ := checked_abi_function inputs.targetLowered edit.wrapperAt wrapperChecks
  obtain ⟨worker⟩ := checked_abi_function inputs.targetLowered edit.installed_worker workerChecks
  exact inputs.relate original wrapper worker

/-- Concrete inputs to the stages linked here. They mention the actual
production edits and the state or fact evidence consumed by their proofs. -/
structure ProductionDriverInputs {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) : Prop where
  cleanup : ∀ {p i f g}, p.functions.val[i.val]? = some f → BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g →
    CleanupSites ctx runtime p i
  fold : ∀ {p q i facts next useExec} (run : FoldExecution p q i facts next useExec),
    Nonempty (FoldSite ctx runtime run)
  inline : ∀ {p q facts next key}, InlineSite.Production p q facts next key →
    Nonempty (ReachableSites runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q)
      (fun related s t => ∀ edit : InlineSite.Production p q facts next key,
        InlineRefinement.Site runtime (ctx.program p) (ctx.program q) edit related s t))
  /-- `bsm::resume_known_starts` before TCO (dropping a `BsStartMatch` on a value that is a match
  context on every execution): assumed, a named premise (row 19 of `Top.OptimizerInputs`). -/
  resume : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
    opt.bsm.resume_known_starts f = ok (n, g) →
    Between runtime ctx.program ctx.initial p (replaceFunction p i g)
  tco : ∀ {p q i} (output : TcoOutput p q i), Nonempty (TcoSites ctx runtime output)
  hoist : ∀ {p i source target old new header} (edit : Bsm.Hoist source target old new i header),
      i.val < p.functions.val.length → Nonempty (Bsm.Linked runtime
        (ctx.program (replaceFunction p i source)) (ctx.program (replaceFunction p i target))
        (ctx.initial (replaceFunction p i source)) (ctx.initial (replaceFunction p i target)) edit)
  finish : ∀ {p i f g}, p.functions.val[i.val]? = some f → (∃ st st', opt.finish_one f st = ok (g, st')) → f ≠ g →
    FinishSites ctx runtime p i
  sroa : ∀ {p q i arity} (edit : Sroa.AppliedOne p q i arity),
    Nonempty (Sroa.ApplicationLink runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q) edit)
  dualAbi : ∀ {p q known witness wid}, opt.dualabi.valid p known witness = ok true →
    ∀ edit : DualAbi.Specialized p q (UScalar.cast .Usize witness.func) wid
      witness.param_types.deref witness.ret_types.deref, Nonempty (DualAbiDriverInputs ctx runtime edit)
  scalar : ScalarDriverSites ctx runtime

theorem ProductionDriverInputs.driver {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime) :
    DriverStageRefinements runtime ctx.program ctx.initial := by
  have cleanup : CleanupLink runtime ctx.program ctx.initial := fun selected ran =>
    cleanup_function_refines selected ran (inputs.cleanup selected ran)
  have inline : ∀ {run out}, opt.opt_inline run = ok out →
      Between runtime ctx.program ctx.initial run.p out.p := by
    intro run out ran
    apply inline_refines runtime ran ctx.program ctx.initial
    intro p q facts next key edit
    obtain ⟨sites⟩ := inputs.inline edit
    exact ⟨sites.related, sites.entry, fun actual s t reached related => sites.atSite s t reached related actual⟩
  exact {
    escape := ctx.escape runtime
    fold := fun ran => fold_refines runtime ran ctx.program ctx.initial
      (fun ran => fold_function_refines ran inputs.fold) cleanup
    inlineTco := fun ran => inline_tco_refines runtime ran ctx.program ctx.initial inline
      inputs.resume (fun ran => tco_function_refines ran inputs.tco)
      (fun {p _ _ i _ _ _} selected ran =>
        hoist_function_refines selected ran (fun edit => inputs.hoist (p := p) (i := i) edit
          (List.getElem?_eq_some_iff.mp selected).1)) cleanup
    sroaDualAbi := fun ran => sroa_dualabi_refines runtime ran ctx.program ctx.initial inputs.sroa (fun valid edit => by
      obtain ⟨coverage⟩ := inputs.dualAbi valid edit
      exact coverage.linked)
    scalar := inputs.scalar.stages inputs.fold cleanup
    finish := {
      one := fun selected ran => finish_function_refines selected ran cleanup (inputs.finish selected ran)
      flags := ctx.finish_flags runtime
    }
  }

/-- Successful production optimization preserves traces and terminal results
between its linked FullSsa endpoints. Each stage uses the extracted
production proof with its local certificates. -/
theorem optimize_program_refines_linked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {source target : Program}
    (ran : opt.optimize_program p plan = ok (.Ok q))
    (before : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some source)
    (after : CoreToFullSsa.program (funIndex := none) q (ctx.external q) = some target) :
    ForwardRewrite.Refines runtime source target (ctx.entry source) (ctx.entry target) := by
  have sound := optimize_program_refines runtime ctx.program ctx.initial inputs.driver ran
  simpa only [Between, DriverProjection.initial, ctx.program_eq before, ctx.program_eq after] using sound

theorem optimize_program_with_stats_refines_linked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats} {source target : Program}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (before : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some source)
    (after : CoreToFullSsa.program (funIndex := none) q (ctx.external q) = some target) :
    ForwardRewrite.Refines runtime source target (ctx.entry source) (ctx.entry target) := by
  have sound := optimize_program_with_stats_refines runtime ctx.program ctx.initial inputs.driver ran
  simpa only [Between, DriverProjection.initial, ctx.program_eq before, ctx.program_eq after] using sound

end BeamcProofs.Opt.Extracted.Pipeline
