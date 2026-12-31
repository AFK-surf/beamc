import BeamcProofs.Opt.Extracted.LocalFixpointReadOnly
import BeamcProofs.Opt.Extracted.ForwardRewrite

namespace BeamcProofs.Opt.Extracted.LocalFixpoint

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite

/-- Rejection leaves every input fact intact. Adoption passes the actual
inductiveness checker and meets the input facts for the selected function. -/
theorem candidate_result {p : ssa.SsaProgram} {fi : Usize} {facts out : opt.facts.Facts}
    {accepted : Bool} (run : opt.fold.local_fixpoint p fi facts = ok (accepted, out)) :
    match accepted with
    | false => out = facts
    | true =>
      ∃ (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite) (candidate : FactRow),
        p.functions.val[fi.val]? = some f ∧
        opt.cfg.def_sites f = ok defs ∧
        opt.fold.local_inductive f p.literals.deref defs.deref candidate.deref facts.rets.deref = ok true ∧
        Meets fi candidate facts.vals f.val_types.len.val out.vals ∧
        out = { facts with vals := out.vals } := by
  unfold opt.fold.local_fixpoint at run
  obtain ⟨f, read, run⟩ := (bind_eq_ok _ _ _).mp run
  dsimp only at run
  split at run
  · cases Result.ok_injective run; rfl
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨checkedFacts, _, _⟩, analyzed, run⟩ := (bind_eq_ok _ _ _).mp run
    have same : checkedFacts = facts := solver_facts analyzed
    subst checkedFacts
    obtain ⟨candidate, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨valid, checked, run⟩ := (bind_eq_ok _ _ _).mp run
    cases valid with
    | false => cases Result.ok_injective run; rfl
    | true =>
      obtain ⟨vals, installed, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨f, defs, candidate, Specret.read_row read, defined, checked, meets installed, rfl⟩

/-- The extracted solver updates its facts and status only. Its executable
projection and initial execution state are independent of both results.
Sound use of the updated facts by a later rewrite is a separate premise
of that rewrite's simulation. -/
theorem semantic_refinement {World : Type} (runtime : Runtime World) {p : ssa.SsaProgram}
    {fi : Usize} {facts next : opt.facts.Facts} {accepted : Bool}
    {external : Exports} {before after : Program} {initial : State World}
    (_run : opt.fold.local_fixpoint p fi facts = ok (accepted, next))
    (source : CoreToFullSsa.program (funIndex := none) p external = some before)
    (target : CoreToFullSsa.program (funIndex := none) p external = some after) :
    Refines runtime before after initial initial := by
  have same := Option.some.inj (source.symm.trans target)
  subst after
  exact ⟨fun _ trace => trace, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩

end BeamcProofs.Opt.Extracted.LocalFixpoint
