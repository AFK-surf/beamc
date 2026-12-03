import BeamcProofs.Opt.FullPassSound.Fold.InstalledFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open FactsCheckProofs (Exec)

/-- Dead-fact cleanup writes Any for an in-bounds definition slot with no
single defining row, or with a defining row outside the executable bitmap. -/
def DeadFactSlot (round : opt.facts.Facts) (fi : Nat)
    (defs : alloc.vec.Vec opt.cfg.DefSite) (id : Nat) : Prop :=
  match defs.val[id]? with
  | none => False
  | some (.Param row _) | some (.Instr row _) => ¬ Exec round fi row.val
  | some .Undef | some .Multi => True

/-- The final production cleanup changes only the value rows. This is a
static property of the unextracted clear_dead_vals loop. -/
structure InstalledCleanup (core : ssa.SsaProgram) (round cleaned : opt.facts.Facts) : Prop where
  returns : cleaned.rets = round.rets
  executable : cleaned.exec = round.exec
  accepted : cleaned.accepted = round.accepted
  slots : ∀ {fi}, ∃ defs : alloc.vec.Vec opt.cfg.DefSite,
    (∀ {f}, core.functions.val[fi]? = some f → opt.cfg.def_sites f = ok defs) ∧
    ∀ {row}, cleaned.vals.val[fi]? = some row →
      ∃ previous, round.vals.val[fi]? = some previous ∧
        previous.val.length = row.val.length ∧
        ∀ {id fact}, row.val[id]? = some fact →
          (DeadFactSlot round fi defs id → fact = .Any) ∧
          (¬ DeadFactSlot round fi defs id → previous.val[id]? = some fact)

/-- Every cleaned claim is either exactly the matched checked claim or
the unrestricted Any, independent of how runtime reads are realized. -/
theorem InstalledCleanup.values {core : ssa.SsaProgram} {round cleaned : opt.facts.Facts}
    {realized : Nat → Nat → FullVal → Prop} (cleanup : InstalledCleanup core round cleaned)
    (known : ValueFacts realized round.vals) : ValueFacts realized cleaned.vals := by
  classical
  intro fi id row fact value stored claim read
  obtain ⟨defs, _, rows⟩ := cleanup.slots (fi := fi)
  obtain ⟨previous, previousAt, _, slots⟩ := rows stored
  by_cases dead : DeadFactSlot round fi defs id
  · cases (slots claim).1 dead
    trivial
  · exact known previousAt ((slots claim).2 dead) read

theorem InstalledCleanup.well_formed {core : ssa.SsaProgram} {round cleaned : opt.facts.Facts}
    (cleanup : InstalledCleanup core round cleaned) (known : FactsWellFormed round) :
    FactsWellFormed cleaned := by
  classical
  refine ⟨?_, cleanup.returns.symm ▸ known.2⟩
  intro fi id row fact stored claim
  obtain ⟨defs, _, rows⟩ := cleanup.slots (fi := fi)
  obtain ⟨previous, previousAt, _, slots⟩ := rows stored
  by_cases dead : DeadFactSlot round fi defs id
  · cases (slots claim).1 dead
    trivial
  · exact known.1 previousAt ((slots claim).2 dead)

end BeamcProofs.Opt.FullPassSound.Fold
