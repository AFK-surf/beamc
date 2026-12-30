import BeamcProofs.Opt.Extracted.PipelineDriverBoundary

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ForwardRewrite (Refines)

/-- The driver uses the actual partial FullSsa translation. External exports
may move with code layout and stay fixed across flag-only edits. The runnable
endpoints of the exported theorem must have successful translations. -/
structure DriverProjection (World : Type) where
  external : ssa.SsaProgram → Exports
  fallback : Program
  entry : Program → State World
  flagExports : ∀ {p q}, EscapeFlags.ProgramRows EscapeFlags.SameOperands p q →
    external p = external q

def DriverProjection.program {World : Type} (ctx : DriverProjection World)
    (p : ssa.SsaProgram) : Program :=
  (CoreToFullSsa.program (funIndex := none) p (ctx.external p)).getD ctx.fallback

def DriverProjection.initial {World : Type} (ctx : DriverProjection World)
    (p : ssa.SsaProgram) : State World := ctx.entry (ctx.program p)

theorem DriverProjection.program_eq {World : Type} (ctx : DriverProjection World)
    {p : ssa.SsaProgram} {code : Program}
    (linked : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some code) : ctx.program p = code := by
  simp [DriverProjection.program, linked]

theorem DriverProjection.flags_refine {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p q : ssa.SsaProgram}
    (rows : EscapeFlags.ProgramRows EscapeFlags.SameOperands p q) :
    Between runtime ctx.program ctx.initial p q := by
  have same : ctx.program p = ctx.program q := by
    unfold DriverProjection.program
    rw [EscapeFlags.program_projection rows, ctx.flagExports rows]
  unfold Between DriverProjection.initial
  rw [same]
  exact refines_refl runtime _ _

theorem DriverProjection.escape {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) : EscapeLink runtime ctx.program ctx.initial := by
  intro p q facts hints noescape stats ran
  exact ctx.flags_refine runtime (EscapeFlags.apply_rows ran).1

theorem finish_flags_rows {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_finish_flags before plan = ok after) :
    EscapeFlags.ProgramRows EscapeFlags.SameOperands before.p after.p := by
  unfold opt.opt_finish_flags at ran
  obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp ran
  split at next
  · cases ok_injective next
    exact ⟨rfl, EscapeFlags.all_self
      (EscapeFlags.FunctionRows.refl (r := EscapeFlags.SameOperands) (fun _ => rfl)) _⟩
  · obtain ⟨⟨_, _⟩, sanitized, saved⟩ := (bind_eq_ok _ _ _).mp next
    cases ok_injective saved
    exact (EscapeFlags.sanitize_flags_rows sanitized).1.weaken (fun _ _ h => h.1)

theorem DriverProjection.finish_flags {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_finish_flags before plan = ok after) :
    Between runtime ctx.program ctx.initial before.p after.p :=
  ctx.flags_refine runtime (finish_flags_rows ran)

theorem replaceFunction_self {p : ssa.SsaProgram} {i : Usize} {f : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) : replaceFunction p i f = p := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp selected
  have same : p.functions.set i f = p.functions := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq, ← found, List.set_getElem_self inside]
  simp only [replaceFunction, same]

/-- The reference simulation supplies finite traces and the exact final
result, including when the source takes a silent prefix before returning. -/
theorem refines_of_simulation {World : Type} {runtime : Runtime World}
    {source target : Program} {s t : State World}
    (sim : StutteringSimulation (step runtime target) (step runtime source))
    (initial : sim.related t s) : Refines runtime source target s t := by
  refine ⟨sim.finite initial, ?_⟩
  intro fuel events final finished
  induction fuel generalizing s t events with
  | zero => simp [TracedStep.run] at finished
  | succ fuel ih =>
    cases outcome : step runtime target t with
    | stuck => simp [TracedStep.run, outcome] at finished
    | blocked trace suspended => simp [TracedStep.run, outcome] at finished
    | done trace result =>
      have returned : trace = events ∧ result = final := by
        simpa only [TracedStep.run, outcome, Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] using finished
      obtain ⟨steps, before, last, _, prefixRun, done, observes⟩ := sim.finished initial outcome
      refine ⟨steps + 1, before ++ last, ?_, observes.trans (congrArg eraseInternalEvents returned.1)⟩
      simpa only [TracedStep.run, done, returned.2] using prefixRun.run 1
    | next trace advanced =>
      obtain ⟨steps, before, next, prefixRun, related, observes, _⟩ := sim.continuing initial outcome
      cases rest : TracedStep.run (step runtime target) fuel advanced with
      | mk suffix returned =>
        have tail : trace ++ suffix = events ∧ returned = some (.inl final) := by
          simpa only [TracedStep.run, outcome, rest, Prod.mk.injEq] using finished
        obtain ⟨later, observed, done, agrees⟩ :=
          ih related suffix (rest.trans (congrArg (suffix, ·) tail.2))
        refine ⟨steps + later, before ++ observed, ?_, ?_⟩
        · simpa only [done] using prefixRun.run later
        · rw [eraseInternalEvents_append, observes, agrees, ← eraseInternalEvents_append, tail.1]

end BeamcProofs.Opt.Extracted.Pipeline
