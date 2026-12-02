import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open Spec (FullVal)
open FactsProofs (gamma)

/-- Per-edge overrides record only facts satisfied by the values
flowing from the predecessor, in the production three-slot table. -/
def ValidEdgeFacts (reads : ssa.ValId → FullVal → Prop) (edge : opt.facts.EdgeRefine) : Prop :=
  edge.n.val ≤ 3 ∧
    ∀ {index : Nat} {id : ssa.ValId} {fact : witness.ValFact} {value : FullVal},
      index < edge.n.val → edge.vals.val[index]? = some id →
      edge.facts.val[index]? = some fact → reads id value → gamma fact (factValue value)

theorem edge_initial {reads : ssa.ValId → FullVal → Prop} {edge : opt.facts.EdgeRefine}
    (created : opt.facts.EdgeRefine.new = ok edge) :
    edge.feasible = true ∧ ValidEdgeFacts reads edge := by
  unfold opt.facts.EdgeRefine.new at created
  cases Result.ok_injective created
  exact ⟨rfl, by simp [ValidEdgeFacts]⟩

/-- Inserting an override preserves feasibility and the validity of
every previously recorded override. -/
theorem edge_add_valid {reads : ssa.ValId → FullVal → Prop}
    {edge updated : opt.facts.EdgeRefine} {id : ssa.ValId} {fact : witness.ValFact}
    (valid : ValidEdgeFacts reads edge)
    (added : ∀ value, reads id value → gamma fact (factValue value))
    (run : opt.facts.EdgeRefine.add edge id fact = ok updated) :
    updated.feasible = edge.feasible ∧ ValidEdgeFacts reads updated := by
  unfold opt.facts.EdgeRefine.add at run
  split at run
  swap
  · cases Result.ok_injective run
    exact ⟨rfl, valid⟩
  rename_i active
  change edge.n.val < 3 at active
  rw [bind_eq_ok] at run
  obtain ⟨ids, wroteIds, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨facts, wroteFacts, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨index, advanced, run⟩ := run
  have idArray := Array.update_spec edge.vals edge.n id (by simpa using active)
  have factArray := Array.update_spec edge.facts edge.n fact (by simpa using active)
  rw [wroteIds, WP.spec_ok] at idArray
  rw [wroteFacts, WP.spec_ok] at factArray
  cases Result.ok_injective run
  refine ⟨rfl, ?_, ?_⟩
  · change index.val ≤ 3
    rw [add1_ok _ _ advanced]
    omega
  · intro k entry value result selected present recorded seen
    change k < index.val at selected
    rw [add1_ok _ _ advanced] at selected
    change ids.val[k]? = some entry at present
    change facts.val[k]? = some value at recorded
    rw [idArray, Array.set_val_eq] at present
    rw [factArray, Array.set_val_eq] at recorded
    by_cases current : k = edge.n.val
    · subst k
      rw [List.getElem?_set_self (by simpa using active)] at present recorded
      cases Option.some.inj present
      cases Option.some.inj recorded
      exact added _ seen
    · rw [List.getElem?_set_ne (Ne.symm current)] at present recorded
      exact valid.2 (by omega) present recorded seen

private theorem array_read {α : Type} {items : Array α 3#usize} {index : Usize} {value : α}
    (inside : index.val < 3) (read : Array.index_usize items index = ok value) :
    items.val[index.val]? = some value := by
  have bounded : index.val < items.val.length := by simpa using inside
  have spec := Array.index_usize_spec items index bounded
  rw [read, WP.spec_ok] at spec
  rw [List.getElem?_eq_getElem bounded, ← spec]

/-- Reading the extracted override table returns a fact valid on this
particular edge, even when several overrides are present. -/
theorem edge_arg_value {reads : ssa.ValId → FullVal → Prop}
    {edge : opt.facts.EdgeRefine} {values : Slice witness.ValFact} {arg : ssa.ValId}
    {learned : witness.ValFact} {value : FullVal}
    (overrides : ValidEdgeFacts reads edge) (actual : reads arg value)
    (initial : ∀ fact, opt.facts.get values arg = ok fact → gamma fact (factValue value))
    (run : opt.facts.edge_arg_fact edge values arg = ok learned) :
    gamma learned (factValue value) := by
  unfold opt.facts.edge_arg_fact at run
  rw [bind_eq_ok] at run
  obtain ⟨first, read, run⟩ := run
  unfold opt.facts.edge_arg_fact_loop at run
  refine Extracted.loop_partial _
    (fun (state : Usize × witness.ValFact × Bool) => gamma state.2.1 (factValue value))
    (fun fact => gamma fact (factValue value)) ?_ _ (initial first read) _ run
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
    rename_i active
    change index.val < edge.n.val at active
    have inside := active.trans_le overrides.1
    cases stored
    swap
    · simp only [ite_true, bind_ok] at step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      cases Result.ok_injective step
      exact valid
    simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at step
    obtain ⟨⟨current, matched⟩, ⟨id, idAt, equal, test, step⟩, finished⟩ := step
    have tests : decide (id = arg) = equal := Result.ok_injective test
    cases equal
    · cases Result.ok_injective step
      change Std.bind (index + 1#usize) _ = _ at finished
      rw [bind_eq_ok] at finished
      obtain ⟨_, _, finished⟩ := finished
      cases Result.ok_injective finished
      exact valid
    · have idIs : id = arg := of_decide_eq_true tests
      subst id
      simp only [ite_true, bind_eq_ok] at step
      obtain ⟨valueFact, readFact, step⟩ := step
      cases Result.ok_injective step
      change Std.bind (index + 1#usize) _ = _ at finished
      rw [bind_eq_ok] at finished
      obtain ⟨_, _, finished⟩ := finished
      cases Result.ok_injective finished
      exact overrides.2 active (array_read inside idAt) (array_read inside readFact) actual

end BeamcProofs.Opt.FullPassSound.Fold
