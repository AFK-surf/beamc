import BeamcProofs.Opt.Extracted.PipelineDriverScalar
import BeamcProofs.Opt.Extracted.PipelineDriverFold
import BeamcProofs.Opt.Extracted.PipelineDriverScalarPasses
import BeamcProofs.Opt.Extracted.PipelineDriverPreheader
import BeamcProofs.Opt.Extracted.PipelineRound
import BeamcProofs.Opt.Extracted.PipelineScalar
import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.Extracted.SroaPhisRefinement
import BeamcProofs.Opt.Extracted.UnboxScalarRefinement

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open FullPassSound.Fold (FoldExecution PeepholeExecution)
open FullPassSound.Gvn (GvnExecution ReferenceExternalEntries)
open FullPassSound.Licm (AppendedPreheader HoistRound LinkedHoistRound HoistRoundSilence)

/-- The verifier and the actual GVN execution supply the selected code and
its function-local verification facts. These are the remaining inputs. -/
structure GvnDriverInputs {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p q : ssa.SsaProgram} {i : Usize} {count : U32}
    (run : GvnExecution p q i count) where
  before : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p)
  after : CoreToFullSsa.program (funIndex := none) q (run.pcLayout.exports (ctx.external p)) = some (ctx.program q)
  exports : ReferenceExternalEntries p (ctx.external p)
  verified : opt.verify_all p = ok true
  bounds : FactReadScope.IndexBounds p
  gvnEdgesFit : FullPassSound.Gvn.SegmentEdgesFit run.original run.segments
  verifierEdgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph →
    graph.slist.val.length < 2 ^ 32
  runtimeLink : (ctx.program p).RuntimeLinked runtime
  entry : DriverCall ctx p q

/-- Each LICM round uses the checker results for the program it read. Its
graph construction supplies the row counts and their bounds. -/
structure LicmDriverInputs {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (round : HoistRound i p q facts next) where
  lowered : LinkedHoistRound round (ctx.program p) (ctx.program q) (ctx.external p)
  wellFormed : opt.wf.check_program p = ok (.Ok ())
  verified : opt.verify_all p = ok true
  bounds : FactReadScope.IndexBounds p
  segmentsFit : ∀ graph, ssa.verify.build_segments round.source = ok graph →
    graph.slist.val.length < 2 ^ 32
  typesFit : round.result.val_types.val.length ≤ 2 ^ 32
  exports : ReferenceExternalEntries p (ctx.external p)
  quiet : HoistRoundSilence round
  runtimeLink : (ctx.program p).RuntimeLinked runtime
  entry : DriverCall ctx p q

structure ScalarDriverSites {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) : Prop where
  compare : ∀ {p q facts next i count} (output : CanonCmps.Rewrite i p q facts next count)
    {b before after known updated n m}
    (edit : CanonCmps.BranchEdit i b output.uses before after known updated n m),
    let prior := replaceFunction p i { output.source with blocks := before }
    let result := replaceFunction p i { output.source with blocks := after }
    Nonempty (CanonCmps.Linked runtime (ctx.program prior) (ctx.program result)
      (ctx.initial prior) (ctx.initial result) edit)
  phis : ∀ {i p q facts next} (edit : SroaPhis.Round i p q facts next),
    Nonempty (SroaPhis.Linked runtime (ctx.program p) (ctx.program q)
      (ctx.initial p) (ctx.initial q) edit)
  unboxScope : ∀ {p q i facts next count} (stages : UnboxScalar.Sequence p q i facts next count),
    UnboxScalar.SupportedScalar p q i facts next count stages
  unboxInteger : ∀ {p q i facts next count} (stages : UnboxScalar.Sequence p q i facts next count)
    (edit : UnboxScalar.IntRewrite p stages.ints i facts stages.intFacts stages.nInt),
    Nonempty (UnboxScalar.IntegerLink runtime (ctx.program p) (ctx.program stages.ints)
      (ctx.initial p) (ctx.initial stages.ints) edit)
  unboxFloat : ∀ {p q i facts next count} (stages : UnboxScalar.Sequence p q i facts next count)
    (edit : Unbox.Rewrite stages.compared stages.floated i stages.comparisonFacts next stages.nFloat),
    Nonempty (Unbox.Linked runtime (ctx.program stages.compared) (ctx.program stages.floated)
      (ctx.initial stages.compared) (ctx.initial stages.floated) edit)
  preheader : ∀ {p q i h ph facts next outside}
    (edit : AppendedPreheader p q i h ph facts next outside),
    Nonempty (RelocatedSites runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q)
      (fun layout s t => PreheaderSite runtime (ctx.program p) (ctx.program q) layout edit s t))
  version : ∀ {p q i header worker body preheader facts next}
    (edit : SpecLoop.Version p q i header worker body preheader facts next),
    Nonempty (SpecLoop.Linked runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q) edit)
  peephole : ∀ {p q i facts next} (run : PeepholeExecution p q i facts next), p ≠ q →
    Nonempty (PeepholeDriverSite ctx runtime run)
  gvn : ∀ {p q i n} (run : GvnExecution p q i n), p ≠ q → Nonempty (GvnDriverInputs ctx runtime run)
  licm : ∀ {p q i facts next} (round : HoistRound i p q facts next),
    Nonempty (LicmDriverInputs ctx runtime round)
  licmTrivialPhis : ∀ {before : ssa.SsaProgram} {i : Usize} {known : opt.facts.Facts}
    {f out : ssa.SsaFunction} (_ : before.functions.val[i.val]? = some f)
    (_ : TrivialPhis.Step f known i out),
    Between runtime ctx.program ctx.initial before
      { before with functions := before.functions.set i out }
  sink : ∀ {p i f g count} (sweep : SinkLayout.Sweep f g count), f ≠ g →
    let before := replaceFunction p i f
    let after := replaceFunction p i g
    Nonempty (RelocatedSites runtime (ctx.program before) (ctx.program after)
      (ctx.initial before) (ctx.initial after)
      (fun layout s t => SinkSimulation.Site runtime (ctx.program before) (ctx.program after) layout sweep s t))
  redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
    DualAbi.CallerSequence caller spec boxed p.functions q.functions →
    Nonempty (DualAbi.Linked runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q))
  specReturn : ∀ {p q worker result}, Specret.Production p q worker result →
    Nonempty (ReachableSites runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q)
      (fun related s t => ∀ edit : Specret.Production p q worker result,
        Specret.Site runtime (ctx.program p) (ctx.program q) edit related s t))

private theorem sink_driver_refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction} {n : U32}
    (sites : ScalarDriverSites ctx runtime)
    (selected : p.functions.val[i.val]? = some f) (ran : opt.sink.sink_boxes f = ok (n, g)) :
    Between runtime ctx.program ctx.initial p (replaceFunction p i g) := by
  let code f := ctx.program (replaceFunction p i f)
  let initial f := ctx.initial (replaceFunction p i f)
  have result : ForwardRewrite.Refines runtime (code f) (code g) (initial f) (initial g) := by
    have history := SinkLayout.sweeps ran
    clear ran
    induction history with
    | initial => exact refines_refl runtime _ _
    | @next input output _ _ _ _ sweep _ earlier =>
      by_cases same : input = output
      · subst output
        exact earlier
      · obtain ⟨linked⟩ := sites.sink (p := p) (i := i) sweep same
        exact earlier.trans
          (SinkSimulation.sweep_semantic_refinement sweep runtime _ _ linked.layout _ _ linked.entry linked.atSite)
  simpa only [code, initial, replaceFunction_self selected] using result

/-- Compose the concrete replay and linking obligations in the order of the
extracted scalar schedule, including its actual round epilogue. -/
theorem ScalarDriverSites.stages {World : Type} {ctx : DriverProjection World} {runtime : Runtime World}
    (sites : ScalarDriverSites ctx runtime)
    (fold : ∀ {p q i facts next} (run : FoldExecution p q i facts next false),
      Nonempty (FoldSite ctx runtime run))
    (cleanup : CleanupLink runtime ctx.program ctx.initial) :
    ScalarStageRefinements runtime ctx.program ctx.initial where
  pre ran := scalar_pre_refines runtime ran ctx.program ctx.initial
    (fun compared => CanonCmps.semantic_refinement runtime compared ctx.program ctx.initial sites.compare)
    (fun folded => fold_function_refines folded fold)
    (fun phis => SroaPhis.semantic_refinement runtime phis ctx.program ctx.initial sites.phis)
    (fun unboxed => UnboxScalar.semantic_refinement runtime unboxed ctx.program ctx.initial
      sites.unboxScope sites.unboxInteger sites.unboxFloat
      (fun sourceAt step => sites.licmTrivialPhis sourceAt step)) cleanup
  speculate ran := scalar_spec_refines runtime ran ctx.program ctx.initial
    (fun prep => spec_preparation_refines prep sites.preheader) sites.version cleanup
  post ran := scalar_post_refines runtime ran ctx.program ctx.initial
    (fun peep => peephole_driver_refines peep sites.peephole)
    (fun gvn => gvn_driver_refines gvn (fun run changed => by
      obtain ⟨site⟩ := sites.gvn run changed
      exact GvnDriverSite.of_checked run site.before site.after site.exports site.verified site.bounds
        site.gvnEdgesFit site.verifierEdgesFit site.runtimeLink site.entry))
    (fun licm => licm_driver_refines licm (fun round => by
      obtain ⟨site⟩ := sites.licm round
      exact LicmDriverSite.of_checked round site.lowered site.wellFormed site.verified site.bounds
        site.segmentsFit site.typesFit site.exports site.quiet site.runtimeLink site.entry)
      (fun sourceAt step => sites.licmTrivialPhis sourceAt step))
    (sink_driver_refines sites) cleanup
  endRound ran := end_round_refines runtime ran ctx.program ctx.initial
    (fun _ done => end_round_skipping_refines runtime done ctx.program ctx.initial sites.redirect (fun edit => by
      obtain ⟨linked⟩ := sites.specReturn edit
      exact ⟨linked.related, linked.entry, fun actual s t reached related => linked.atSite s t reached related actual⟩))

end BeamcProofs.Opt.Extracted.Pipeline
