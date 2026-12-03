import BeamcProofs.Opt.Extracted.DualAbiRedirect
import BeamcProofs.Opt.Extracted.DualAbiSimulation
import BeamcProofs.Opt.Extracted.DualAbiProduction
import BeamcProofs.Opt.Extracted.DualAbiCallSites
import BeamcProofs.Opt.Extracted.SpecretRefinement

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ForwardRewrite ProgramSimulation

variable {World : Type}

/-- The link distinguishes changed calling-convention steps, extra
wrapper work, and the computation retained from the original body. -/
inductive Site (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | workerCall : CallSite runtime source target related s t → Site runtime source target related s t
  | workerReturn : ReturnSite source target related s t → Site runtime source target related s t
  | wrapper {next : State World} : Specret.ReplayStep runtime target t next → related s next →
      Site runtime source target related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target related s t

/-- The projected programs need a linked relation on reachable states.
Its coverage supplies source and worker locations, live values and stack
frames at the sites affected by this production edit. -/
structure Linked (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World) where
  related : State World → State World → Prop
  entry : related s₀ t₀
  cover : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site runtime source target related s t

theorem Linked.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    (linked : Linked runtime source target s₀ t₀) : Refines runtime source target s₀ t₀ := by
  have matching (s t) (reachable : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : linked.related s t) : MatchStep (step runtime source) linked.related s (step runtime target t) := by
    cases linked.cover s t reachable related with
    | workerCall site => exact site.matches
    | workerReturn site => exact site.matches
    | wrapper hidden related => exact hidden.matches related
    | retained step => exact step
  exact ⟨observable_trace_refines_paired runtime source target linked.related s₀ t₀ linked.entry matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ linked.entry done⟩

/-- Compose the per-specialization links in the actual order in which
the production witness pass installs workers and wrappers. -/
theorem semantic_refinement (runtime : Runtime World) {p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} {marked finalMarks : opt.util.BitSet}
    {ws : Slice witness.FuncTypeWitness} {specs : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marked = ok (specs, q, updated, finalMarks))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
      Specialized before after (UScalar.cast .Usize w.func) wid w.param_types.deref w.ret_types.deref →
      Nonempty (Linked runtime (program before) (program after) (initial before) (initial after))) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  have along {finished : ssa.SsaProgram} {i : Nat} {recorded : List opt.dualabi.Spec}
      (sequence : WitnessSequence ws p i finished recorded) :
      Refines runtime (program p) (program finished) (initial p) (initial finished) := by
    induction sequence with
    | initial => exact ⟨fun _ seen => seen, fun fuel events _ finished => ⟨fuel, events, finished, rfl⟩⟩
    | advance _ action prior =>
      cases action with
      | skip => exact prior
      | apply _ _ accepted applied =>
        obtain ⟨edit⟩ := apply_witness_production applied
        obtain ⟨linked⟩ := link accepted edit
        exact prior.trans linked.refines
  exact along (production_sequence run)

/-- The production call-site sweep composes independently after witness
application. Each edit supplies its own linked reachable-site relation. -/
theorem redirect_semantic_refinement (runtime : Runtime World) {p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} {specs : Slice opt.dualabi.Spec}
    (run : opt.dualabi.redirect_all p facts specs = ok (q, updated))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after : ssa.SsaProgram} {caller spec boxed},
      CallerSequence caller spec boxed before.functions after.functions →
      Nonempty (Linked runtime (program before) (program after) (initial before) (initial after))) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  obtain ⟨_, _, _, _, sequence⟩ := redirect_production_sequence run
  clear run
  induction sequence with
  | initial => exact ⟨fun _ seen => seen, fun fuel events _ finished => ⟨fuel, events, finished, rfl⟩⟩
  | @apply before after _ _ _ _ _ _ _ _ _ edit prior =>
    obtain ⟨_, _, _, _, _, rewritten⟩ := redirect_caller_production edit
    obtain ⟨linked⟩ := link (before := before) (after := after) rewritten
    exact prior.trans linked.refines

end BeamcProofs.Opt.Extracted.DualAbi
