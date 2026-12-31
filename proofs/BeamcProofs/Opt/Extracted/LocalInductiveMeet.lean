import BeamcProofs.Opt.Extracted.LocalFixpointRefinement
import BeamcProofs.Opt.FactsSound

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsProofs (V gamma meet_sound)
open LocalFixpoint (FactRow FactTable Meets)

/-- An assignment may omit values that are not defined at the execution site. -/
def RowHolds (assignment : Nat → Option V) (row : FactRow) : Prop :=
  ∀ (i : Nat) fact value, row.val[i]? = some fact → assignment i = some value → gamma fact value

def TableHolds (assignment : Nat → Nat → Option V) (table : FactTable) : Prop :=
  ∀ (fi : Nat) row, table.val[fi]? = some row → RowHolds (assignment fi) row

/-- Every write of the actual adoption loop preserves sound facts when
the old and proposed claims both hold for all observed values. -/
theorem meets_preserves {fi : Usize} {candidate : FactRow} {initial final : FactTable} {count : Nat}
    (writes : Meets fi candidate initial count final) {assignment : Nat → Nat → Option V}
    (original : TableHolds assignment initial) (proposed : RowHolds (assignment fi.val) candidate) :
    TableHolds assignment final := by
  induction writes with
  | start => exact original
  | @append i before row old given merged _ atRow atOld atGiven meet prior =>
    intro fn current currentAt
    rw [alloc.vec.Vec.set_val_eq] at currentAt
    by_cases sameFn : fi.val = fn
    · subst fn
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      rw [List.getElem?_set_self inside] at currentAt
      have installed := Option.some.inj currentAt
      subst current
      intro slot fact value read observed
      rw [alloc.vec.Vec.set_val_eq] at read
      by_cases sameSlot : i.val = slot
      · subst slot
        have inner := (List.getElem?_eq_some_iff.mp atOld).1
        rw [List.getElem?_set_self inner] at read
        have found := Option.some.inj read
        subst fact
        obtain ⟨expected, evaluated, holds⟩ := meet_sound old given value
          (prior fi.val row atRow i.val old value atOld observed)
          (proposed i.val given value atGiven observed)
        change opt.facts.meet old given = ok merged at meet
        have same := Result.ok_injective (evaluated.symm.trans meet)
        exact same ▸ holds
      · rw [List.getElem?_set_ne sameSlot] at read
        exact prior fi.val row atRow slot fact value read observed
    · rw [List.getElem?_set_ne sameFn] at currentAt
      exact prior fn current currentAt

/-- The coherence condition is required only for the actual candidate
accepted by the production inductiveness checker. -/
theorem adopted_facts_hold {p : ssa.SsaProgram} {fi : Usize} {facts out : opt.facts.Facts}
    {accepted : Bool} (run : opt.fold.local_fixpoint p fi facts = ok (accepted, out))
    {assignment : Nat → Nat → Option V} (original : TableHolds assignment facts.vals)
    (candidateHolds : ∀ f defs candidate, p.functions.val[fi.val]? = some f →
      opt.cfg.def_sites f = ok defs →
      opt.fold.local_inductive f p.literals.deref defs.deref candidate.deref facts.rets.deref = ok true →
      RowHolds (assignment fi.val) candidate) : TableHolds assignment out.vals := by
  have result := LocalFixpoint.candidate_result run
  cases accepted with
  | false => cases result; exact original
  | true =>
    obtain ⟨f, defs, candidate, read, defined, checked, writes, _⟩ := result
    exact meets_preserves writes original (candidateHolds f defs candidate read defined checked)

end BeamcProofs.Opt.Extracted.LocalInductive
