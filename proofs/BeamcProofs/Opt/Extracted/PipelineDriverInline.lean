import BeamcProofs.Opt.Extracted.PipelineDriverProjection
import BeamcProofs.Opt.Extracted.BsmRefinement

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ProgramSimulation (PairedReachable Relocation StateAgreement)

variable {World : Type} {runtime : Runtime World} {ctx : DriverProjection World}

/-- Evidence for the actual tail-call edit, including its entry relocation,
backedge arguments and any reduction charge inserted by production TCO. -/
structure TcoSites (ctx : DriverProjection World) (runtime : Runtime World)
    (p q : ssa.SsaProgram) (i : Usize) where
  external : Exports
  source : CoreToFullSsa.program p external = some (ctx.program p)
  target : CoreToFullSsa.program q external = some (ctx.program q)
  layout : Relocation
  entry : StateAgreement layout (ctx.initial p) (ctx.initial q)
  sites : ∀ (output : TcoOutput p q i) s t,
    PairedReachable (step runtime (ctx.program p)) (step runtime (ctx.program q))
      (ctx.initial p) (ctx.initial q) s t →
    StateAgreement layout s t → NativeTco.NativeSite runtime (ctx.program p) (ctx.program q) output layout s t

theorem tco_function_refines {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {n : U32}
    (ran : opt.tco.tco p i facts = ok (n, q, next))
    (sites : q ≠ p → Nonempty (TcoSites ctx runtime p q i)) :
    Between runtime ctx.program ctx.initial p q := by
  by_cases same : q = p
  · subst q
    exact refines_refl runtime _ _
  · obtain ⟨site⟩ := sites same
    exact NativeTco.tco_semantic_refinement runtime ran site.source site.target site.layout
      (ctx.initial p) (ctx.initial q) site.entry (fun eq => by rw [eq]) site.sites

theorem hoist_function_refines {p : ssa.SsaProgram} {f g : ssa.SsaFunction}
    {i : Usize} {facts next : opt.facts.Facts} {n : U32}
    (selected : p.functions.val[i.val]? = some f)
    (ran : opt.bsm.hoist_starts f facts i = ok (n, g, next))
    (site : ∀ {before after old new header} (edit : Bsm.Hoist before after old new i header),
      Nonempty (Bsm.Linked runtime
        (ctx.program (replaceFunction p i before)) (ctx.program (replaceFunction p i after))
        (ctx.initial (replaceFunction p i before)) (ctx.initial (replaceFunction p i after)) edit)) :
    Between runtime ctx.program ctx.initial p (replaceFunction p i g) := by
  have proof := Bsm.semantic_refinement runtime ran (fun fn => ctx.program (replaceFunction p i fn))
    (fun fn => ctx.initial (replaceFunction p i fn)) (fun edit => site edit)
  simpa only [replaceFunction_self selected] using proof

end BeamcProofs.Opt.Extracted.Pipeline
