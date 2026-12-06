import BeamcProofs.Opt.Extracted.PipelineDriverProjection
import BeamcProofs.Opt.Extracted.BsmProgramInstantiation

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ProgramSimulation (PairedReachable Relocation StateAgreement MatchStep observable_trace_refines_paired)

variable {World : Type} {runtime : Runtime World} {ctx : DriverProjection World}

/-- Evidence for the actual tail-call edit, including its entry relocation,
backedge arguments and any reduction charge inserted by production TCO. -/
structure TcoSites (ctx : DriverProjection World) (runtime : Runtime World)
    {p q : ssa.SsaProgram} {i : Usize} (output : TcoOutput p q i) where
  layout : Relocation
  entry : StateAgreement layout (ctx.initial p) (ctx.initial q)
  sites : ∀ s t,
    PairedReachable (step runtime (ctx.program p)) (step runtime (ctx.program q))
      (ctx.initial p) (ctx.initial q) s t →
    StateAgreement layout s t → NativeTco.NativeSite runtime (ctx.program p) (ctx.program q) output layout s t

theorem tco_function_refines {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {n : U32}
    (ran : opt.tco.tco p i facts = ok (n, q, next))
    (sites : ∀ output : TcoOutput p q i, Nonempty (TcoSites ctx runtime output)) :
    Between runtime ctx.program ctx.initial p q := by
  rcases tco_output ran with ⟨_, rfl, _⟩ | changed
  · exact refines_refl runtime _ _
  · obtain ⟨output⟩ := changed
    obtain ⟨site⟩ := sites output
    have matched (s t) (reached : PairedReachable
        (step runtime (ctx.program p)) (step runtime (ctx.program q)) (ctx.initial p) (ctx.initial q) s t)
        (related : StateAgreement site.layout s t) :
        MatchStep (step runtime (ctx.program p)) (StateAgreement site.layout) s
          (step runtime (ctx.program q) t) := (site.sites s t reached related).match related
    exact ⟨observable_trace_refines_paired runtime _ _ _ _ _ site.entry matched,
      fun _ _ _ done => NativeTco.matched_final_run matched ⟨[], [], .refl _, .refl _, rfl⟩ site.entry done⟩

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

/-- Concrete `CoreToFullSsa.program` BSM function refinement: replaces `Bsm.Linked` with
purely static `HoistProgramWf` + `HoistBeforeSsaWf` + `HoistSourceStaticWf` per edit! -/
theorem hoist_function_refines_closed {p : ssa.SsaProgram} {f g : ssa.SsaFunction}
    {i : Usize} {facts next : opt.facts.Facts} {n : U32}
    {external : Exports} (call : FullPassSound.ExportedCall) (process : Process World)
    (selected : p.functions.val[i.val]? = some f)
    (ran : BsmExt.opt.bsm.hoist_starts f facts i = ok (n, g, next))
    (projs : ∀ fn, ∃ code pt, CoreToFullSsa.program (replaceFunction p i fn) external = some code ∧
      call.entry code = some pt)
    (wf : ∀ {before after old new header} (edit : Bsm.Hoist before after old new i header),
      Bsm.SoleUseAtStart before header edit.index edit.parameter →
      Bsm.HasContextEdge before edit.position edit.marks edit.incoming →
      Bsm.HoistProgramWf (replaceFunction p i before) i header before external ∧
      Bsm.HoistBeforeSsaWf edit ∧
      ∀ {source target : Program} (lay : Bsm.HoistExtProgramLayout source target edit),
        Nonempty (Bsm.HoistSourceStaticWf runtime lay)) :
    let prog (fn : ssa.SsaFunction) : Program := (projs fn).choose
    let init (fn : ssa.SsaFunction) : State World := State.initial (projs fn).choose_spec.choose process call.args
    ForwardRewrite.Refines runtime (prog f) (prog g) (init f) (init g) := by
  intro prog init
  exact Bsm.semantic_refinement_ext runtime ran prog init fun {before after _ _ _} edit hsole hctx => by
    have hspecBefore := (projs before).choose_spec.choose_spec
    have hspecAfter := (projs after).choose_spec.choose_spec
    have hrepAt : (replaceFunction p i before).functions.val[i.val]? = some before := by
      simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
    have hrepSet : replaceFunction (replaceFunction p i before) i after = replaceFunction p i after := by
      simp only [replaceFunction]
      congr 1
      apply alloc.vec.Vec.ext
      simp [alloc.vec.Vec.set_val_eq]
    obtain ⟨hpwf, hbwf, hswf⟩ := wf edit hsole hctx
    exact ⟨Bsm.hoistConcrete_toLinked hrepAt edit hsole hspecBefore.1 (hrepSet ▸ hspecAfter.1)
      hpwf hbwf (fun lay => Classical.choice (hswf lay)) call process hspecBefore.2 hspecAfter.2⟩

end BeamcProofs.Opt.Extracted.Pipeline
