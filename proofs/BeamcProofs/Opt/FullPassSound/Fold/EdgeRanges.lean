import BeamcProofs.Opt.FullPassSound.Fold.FactRanges
import BeamcProofs.Opt.FullPassSound.Fold.EdgeFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

structure EdgeFactRanges (edge : opt.facts.EdgeRefine) : Prop where
  slots : ∀ {index : Nat} {fact : witness.ValFact}, edge.facts.val[index]? = some fact → FactWellFormed fact

theorem empty_edge_fact_ranges {edge : opt.facts.EdgeRefine}
    (built : opt.facts.EdgeRefine.new = ok edge) : EdgeFactRanges edge := by
  unfold opt.facts.EdgeRefine.new at built
  cases Result.ok_injective built
  refine ⟨?_⟩
  intro index fact read
  have member := List.mem_of_getElem? read
  change fact ∈ List.replicate 3 witness.ValFact.Any at member
  cases (List.mem_replicate.mp member).2
  trivial

theorem add_edge_fact_ranges {first last : opt.facts.EdgeRefine} {id : ssa.ValId} {fact : witness.ValFact}
    (prior : EdgeFactRanges first) (inserted : FactWellFormed fact)
    (added : opt.facts.EdgeRefine.add first id fact = ok last) : EdgeFactRanges last := by
  unfold opt.facts.EdgeRefine.add at added
  split at added
  · rename_i within
    simp only [bind_eq_ok] at added
    obtain ⟨ids, _, facts, write, index, _, added⟩ := added
    have actual := Array.update_spec first.facts first.n fact (by simpa using within)
    rw [write, WP.spec_ok] at actual
    cases Result.ok_injective added
    refine ⟨?_⟩
    intro slot result read
    change facts.val[slot]? = some result at read
    rw [actual, Array.set_val_eq] at read
    by_cases same : slot = first.n.val
    · subst slot
      rw [List.getElem?_set_self (by simpa using within)] at read
      exact (Option.some.inj read) ▸ inserted
    · rw [List.getElem?_set_ne (Ne.symm same)] at read
      exact prior.slots read
  · cases Result.ok_injective added
    exact prior

theorem get_fact_range {values : Slice witness.ValFact} {id : ssa.ValId} {fact : witness.ValFact}
    (known : ∀ item ∈ values.val, FactWellFormed item)
    (gets : opt.facts.get values id = ok fact) : FactWellFormed fact := by
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.getP, List.getD_eq_getElem?_getD] at gets
  cases read : values.val[id.val]? with
  | none => rw [read] at gets; cases Result.ok_injective gets; trivial
  | some claim =>
    rw [read] at gets
    cases Result.ok_injective gets
    exact known claim (List.mem_of_getElem? read)

/-- Every value selected from the production edge override table has a
well-formed range if the original row and stored overrides do. -/
theorem edge_argument_fact_range {edge : opt.facts.EdgeRefine} {vals : Slice witness.ValFact}
    {arg : ssa.ValId} {learned : witness.ValFact}
    (input : ∀ item ∈ vals.val, FactWellFormed item)
    (ranges : EdgeFactRanges edge)
    (run : opt.facts.edge_arg_fact edge vals arg = ok learned) : FactWellFormed learned := by
  unfold opt.facts.edge_arg_fact at run
  rw [bind_eq_ok] at run
  obtain ⟨first, read, run⟩ := run
  unfold opt.facts.edge_arg_fact_loop at run
  refine Extracted.loop_partial _ (fun (state : Usize × witness.ValFact × Bool) => FactWellFormed state.2.1)
    FactWellFormed ?_ _ (get_fact_range input read) _ run
  rintro ⟨index, fact, stored⟩ valid
  constructor
  · intro result done
    change opt.facts.edge_arg_fact_loop.body edge arg index fact stored = ok (.done result) at done
    simp only [opt.facts.edge_arg_fact_loop.body] at done
    split at done
    · cases stored <;> simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact valid
  · rintro ⟨next, refined, found⟩ step
    change opt.facts.edge_arg_fact_loop.body edge arg index fact stored = ok (.cont (next, refined, found)) at step
    simp only [opt.facts.edge_arg_fact_loop.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    cases stored
    swap
    · simp only [ite_true, bind_ok] at step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      cases Result.ok_injective step
      exact valid
    simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at step
    obtain ⟨⟨current, matched⟩, ⟨id, _, equal, test, step⟩, finished⟩ := step
    cases equal
    · cases Result.ok_injective step
      change Std.bind (index + 1#usize) _ = _ at finished
      rw [bind_eq_ok] at finished
      obtain ⟨_, _, done⟩ := finished
      cases Result.ok_injective done
      exact valid
    · simp only [ite_true, bind_eq_ok] at step
      obtain ⟨valueFact, readFact, step⟩ := step
      cases Result.ok_injective step
      change Std.bind (index + 1#usize) _ = _ at finished
      rw [bind_eq_ok] at finished
      obtain ⟨_, _, done⟩ := finished
      cases Result.ok_injective done
      unfold Array.index_usize at readFact
      split at readFact
      · exact (fail_not_ok readFact).elim
      · rename_i stored lookup
        cases Result.ok_injective readFact
        exact ranges.slots (index := index.val) lookup

end BeamcProofs.Opt.FullPassSound.Fold
