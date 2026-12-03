import BeamcProofs.Opt.FullPassSound.Fold.LocalActivation
import BeamcProofs.Opt.FullPassSound.Fold.CheckedEntryFacts
import BeamcProofs.Opt.FullPassSound.Fold.LocalSeedUpdates

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand)

/-- Use the actual installed parameter facts to establish the local
candidate at a reference entry. The local solve supplies the comparison. -/
theorem ScopedFacts.local_candidate_entry
    {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {fi : Usize} {facts : opt.facts.Facts}
    {args : List FullVal} {process : Process World} {candidate : alloc.vec.Vec witness.ValFact}
    (count : args.length = code.entry.params.val.length)
    (stored : ∀ p ∈ code.entry.params.val,
      ∃ seed learned, opt.facts.Facts.val facts fi p = ok seed ∧
        candidate.val[p.val]? = some learned ∧ opt.facts.leq seed learned = ok true)
    (seeds : ∀ {index : Nat} {id : ssa.ValId} {value : FullVal} {seed : witness.ValFact},
      code.entry.params.val[index]? = some id → args[index]? = some value →
      opt.facts.Facts.val facts fi id = ok seed → FactsProofs.gamma seed (factValue value)) :
    ScopedFacts code candidate.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs :=
  fun {_ _} scope read => ScopedFacts.initial count (by
    intro index id value atParam observed
    obtain ⟨seed, learned, fetched, atLearned, covers⟩ := stored id (List.mem_of_getElem? atParam)
    rw [FactsCheckProofs.deref_val, FactsCheckProofs.getP, List.getD_eq_getElem?_getD, atLearned]
    exact FactsProofs.leq_sound seed learned covers (factValue value) (seeds atParam observed fetched))
    process scope read

/-- Extract the candidate facts on the exact source function from a local
activation proof. Missing facts keep the production default. -/
theorem local_candidate_value_facts
    {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
    {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (sound : ∀ {state : State World} {process : Process World} {args : List FullVal}
      {callers : List Continuation}, ProgramReachable runtime program state →
      ReachableReferenceRun code.cfg runtime program process args callers state →
      Nonempty (CheckedActivation code candidate.deref defs.deref state)) :
    ∀ {index : Nat} {fact : witness.ValFact} {value : FullVal},
      candidate.val[index]? = some fact →
      ReferenceSlotValues code runtime fi fi.val index value → FactsProofs.gamma fact (factValue value) := by
  intro index fact value read observed
  obtain ⟨_, id, initial, args, callers, state, rfl, reached, history, scope, valueRead⟩ := observed
  obtain ⟨active⟩ := sound reached history
  have checked := active.known scope valueRead
  rw [FactsCheckProofs.deref_val, FactsCheckProofs.getP, List.getD_eq_getElem?_getD, read, Option.getD_some] at checked
  exact checked


/-- An accepted local solve preserves the source value facts. Its exact
entry comparisons transfer the old parameter facts into the checked candidate. -/
theorem local_fixpoint_seeded_values
    {core : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    (atFunction : core.functions.val[fi.val]? = some f)
    (ran : opt.fold.local_fixpoint core fi before = ok (true, after))
    (prior : ValueFacts (ReferenceSlotValues code runtime fi) before.vals)
    (valid : ∀ {id fact}, id ∈ code.entry.params.val →
      opt.facts.Facts.val before fi id = ok fact → FactWellFormed fact)
    (activation : ∀ {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite},
      opt.cfg.def_sites f = ok defs →
      opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref before.rets.deref = ok true →
      (∀ id ∈ code.entry.params.val,
        ∃ seed learned, opt.facts.Facts.val before fi id = ok seed ∧
          candidate.val[id.val]? = some learned ∧ opt.facts.leq seed learned = ok true) →
      ∀ {state : State World} {process : Process World} {args : List FullVal} {callers : List Continuation},
        ProgramReachable runtime program state →
        ReachableReferenceRun code.cfg runtime program process args callers state →
        Nonempty (CheckedActivation code candidate.deref defs.deref state)) :
    ValueFacts (ReferenceSlotValues code runtime fi) after.vals := by
  have atEntry : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  obtain ⟨defs, candidate, input, rfl, definitions, validated, meet, _, _, _, seeds⟩ :=
    local_candidate_keeps_entry atFunction atEntry valid ran
  intro function id row fact value rowAt factAt observed
  exact local_fixpoint_meet_preserves (realized := ReferenceSlotValues code runtime fi) prior
    (fun {_ _ _} atFact seen => local_candidate_value_facts
      (fun reached history => activation definitions validated seeds reached history) atFact seen)
    meet rowAt factAt observed

end BeamcProofs.Opt.FullPassSound.Fold
