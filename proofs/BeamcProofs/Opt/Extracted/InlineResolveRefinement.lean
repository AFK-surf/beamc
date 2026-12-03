import BeamcProofs.Opt.Extracted.InlineResolveProduction
import BeamcProofs.Opt.Extracted.InlineRefinement

namespace BeamcProofs.Opt.Extracted.InlineResolve

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite ProgramSimulation

/-- Resolution checks the original site. Applying a stable key checks the
current caller and callee again, including the module-sensitive NIF guard. -/
theorem used_key {original current output : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : Keys} {key : opt.inline.InlineKey}
    {facts after : opt.facts.Facts} (resolve : opt.inline.resolve original plans recursive = ok keys)
    (selected : key ∈ keys.val) (applySite : opt.inline.inline_site current facts key = ok (true, output, after)) :
    Nonempty (Resolved original.functions plans recursive key) ∧
      Nonempty (InlineSite.Production current output facts after key) :=
  ⟨production resolve selected, InlineSite.production applySite⟩

theorem semantic_refinement {World : Type} (runtime : Runtime World)
    {original current output : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : Keys} {key : opt.inline.InlineKey} {facts after : opt.facts.Facts}
    (resolve : opt.inline.resolve original plans recursive = ok keys) (selected : key ∈ keys.val)
    (applySite : opt.inline.inline_site current facts key = ok (true, output, after))
    (source target : Program) (s₀ t₀ : State World)
    (related : State World → State World → Prop) (entry : related s₀ t₀)
    (cover : ∀ (_ : Resolved original.functions plans recursive key)
      (applied : InlineSite.Production current output facts after key) s t,
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t → related s t →
      InlineRefinement.Site runtime source target applied related s t) :
    Refines runtime source target s₀ t₀ := by
  obtain ⟨originalSite⟩ := production resolve selected
  exact InlineRefinement.semantic_refinement runtime applySite source target s₀ t₀ related entry (cover originalSite)

end BeamcProofs.Opt.Extracted.InlineResolve
