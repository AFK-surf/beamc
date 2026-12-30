import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FullPassSound.Fold.Instructions
import BeamcProofs.Opt.FullPassSound.Fold.ArmRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Spec (FullVal)
open FactsProofs (gamma)

private def joinEdge (fi : Usize) (f : ssa.SsaFunction) (cfg : opt.cfg.Cfg)
    (defs : alloc.vec.Vec opt.cfg.DefSite) (k : Usize) (facts : opt.facts.Facts)
    (edge : U32 × U32) (acc : Option witness.ValFact) :
    Result (opt.facts.Facts × Option witness.ValFact) := do
  let reachable ← opt.cfg.Cfg.reachable cfg (UScalar.cast .Usize edge.1)
  if reachable then
    let arg ← opt.rewrite.edge_arg f edge.1 edge.2 k
    match arg with
    | none => ok (facts, acc)
    | some arg =>
      let values ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) facts.vals fi
      let edgeFact ← opt.fold.edge_fact f defs.deref values.deref edge.1 edge.2 arg
      let learned ← match edgeFact with
        | none => ok acc
        | some fresh =>
          do
          let merged ← match acc with
            | none => ok fresh
            | some old => opt.facts.join fresh old
          ok (some merged)
      ok (facts, learned)
  else ok (facts, acc)

/-- A reference transfer through this edge witnesses its real pre-existing
argument and a nonempty, valid production edge refinement. -/
def IncomingValid (fi : Usize) (f : ssa.SsaFunction) (cfg : opt.cfg.Cfg)
    (defs : alloc.vec.Vec opt.cfg.DefSite) (k : Usize) (facts : opt.facts.Facts)
    (incoming : U32 × U32 → FullVal → Prop) : Prop :=
  ∀ edge value, incoming edge value →
    opt.cfg.Cfg.reachable cfg (UScalar.cast .Usize edge.1) = ok true ∧
    ∃ arg, opt.rewrite.edge_arg f edge.1 edge.2 k = ok (some arg) ∧
      ∀ {values candidate}, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) facts.vals fi = ok values →
        opt.fold.edge_fact f defs.deref values.deref edge.1 edge.2 arg = ok candidate →
        ∃ fact, candidate = some fact ∧ gamma fact (factValue value)

private theorem extend_join {fi : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {k : Usize} {facts : opt.facts.Facts}
    {edge : U32 × U32} {acc next : Option witness.ValFact} {v : FullVal}
    {incoming : U32 × U32 → FullVal → Prop}
    (sound : IncomingValid fi f cfg defs k facts incoming)
    (joined : joinEdge fi f cfg defs k facts edge acc = ok (facts, next))
    (fromPrefix : (∃ fact, acc = some fact ∧ gamma fact (factValue v)) ∨ incoming edge v) :
    ∃ fact, next = some fact ∧ gamma fact (factValue v) := by
  rcases fromPrefix with ⟨old, rfl, valid⟩ | entered
  · unfold joinEdge at joined
    rw [bind_eq_ok] at joined
    obtain ⟨reachable, _, joined⟩ := joined
    cases reachable
    · cases Result.ok_injective joined
      exact ⟨old, rfl, valid⟩
    · simp only [ite_true] at joined
      rw [bind_eq_ok] at joined
      obtain ⟨arg, _, joined⟩ := joined
      cases arg with
      | none =>
        cases Result.ok_injective joined
        exact ⟨old, rfl, valid⟩
      | some arg =>
        dsimp only at joined
        rw [bind_eq_ok] at joined
        obtain ⟨values, _, joined⟩ := joined
        rw [bind_eq_ok] at joined
        obtain ⟨edgeFact, _, joined⟩ := joined
        cases edgeFact with
        | none =>
          simp only [bind_ok] at joined
          exact ⟨old, (congrArg Prod.snd (Result.ok_injective joined)).symm, valid⟩
        | some fresh =>
          obtain ⟨result, combined, known⟩ := FactsProofs.join_sound fresh old (factValue v) (.inr valid)
          simp only [combined, bind_ok] at joined
          exact ⟨result, (congrArg Prod.snd (Result.ok_injective joined)).symm, known⟩
  · obtain ⟨reachable, arg, onEdge, soundFact⟩ := sound _ _ entered
    simp only [joinEdge, reachable, bind_ok, ite_true, onEdge, bind_eq_ok] at joined
    obtain ⟨values, row, candidate, refined, joined⟩ := joined
    obtain ⟨fact, rfl, valid⟩ := soundFact row refined
    cases acc with
    | none =>
      obtain ⟨learned, read, finished⟩ := joined
      dsimp only at read
      simp only [bind_ok] at read
      cases Result.ok_injective read
      exact ⟨fact, (congrArg Prod.snd (Result.ok_injective finished)).symm, valid⟩
    | some old =>
      obtain ⟨result, combined, known⟩ := FactsProofs.join_sound fact old (factValue v) (.inl valid)
      simp only [combined, bind_ok] at joined
      obtain ⟨learned, read, finished⟩ := joined
      cases Result.ok_injective read
      exact ⟨result, (congrArg Prod.snd (Result.ok_injective finished)).symm, known⟩

private theorem edge_step {fi : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {k : Usize} {facts facts' : opt.facts.Facts}
    {edges : alloc.vec.Vec (U32 × U32)} {acc next : Option witness.ValFact} {index finish : Usize}
    (run : opt.fold.rederive_loop0_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs k edges facts acc index = ok (.cont (facts', next, finish))) :
    facts' = facts ∧ finish.val = index.val + 1 ∧ index.val < edges.val.length ∧
      ∃ edge, edges.val[index.val]? = some edge ∧ joinEdge fi f cfg defs k facts edge acc = ok (facts, next) := by
  cases f with
  | mk id m n arity conv params returns blocks types =>
    cases cfg with
    | mk succs preds rpo rpoIndex idom pre last =>
      simp only [opt.fold.rederive_loop0_loop0_loop0.body] at run
      split at run
      swap
      · cases Result.ok_injective run
      rename_i accessible
      rw [bind_eq_ok] at run
      obtain ⟨edge, read, run⟩ := run
      obtain ⟨pred, arm⟩ := edge
      let cfg : opt.cfg.Cfg := ⟨succs, preds, rpo, rpoIndex, idom, pre, last⟩
      let fn : ssa.SsaFunction := ⟨id, m, n, arity, conv, params, returns, blocks, types⟩
      simp only [lift, bind_ok] at run
      change Std.bind (opt.cfg.Cfg.reachable cfg (UScalar.cast .Usize pred)) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨reach, tested, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨records, combined⟩, found, computed⟩ := run
      have location : joinEdge fi fn cfg defs k facts (pred, arm) acc = ok (records, combined) := by
        unfold joinEdge
        rw [tested, bind_ok]
        exact found
      have same : records = facts := by
        unfold joinEdge at location
        rw [bind_eq_ok] at location
        obtain ⟨reachable, _, located⟩ := location
        cases reachable
        · exact (congrArg Prod.fst (Result.ok_injective located)).symm
        · simp only [ite_true] at located
          rw [bind_eq_ok] at located
          obtain ⟨arg, _, located⟩ := located
          cases arg with
          | none => exact (congrArg Prod.fst (Result.ok_injective located)).symm
          | some a =>
            dsimp only at located
            rw [bind_eq_ok] at located
            obtain ⟨values, _, located⟩ := located
            rw [bind_eq_ok] at located
            obtain ⟨edgeFact, _, located⟩ := located
            rw [bind_eq_ok] at located
            obtain ⟨learned, _, located⟩ := located
            exact (congrArg Prod.fst (Result.ok_injective located)).symm
      subst records
      change Std.bind (index + 1#usize) _ = _ at computed
      rw [bind_eq_ok] at computed
      obtain ⟨ended, advanced, computed⟩ := computed
      cases Result.ok_injective computed
      exact ⟨rfl, add1_ok _ _ advanced, accessible, (pred, arm), vector_index.mp read, location⟩

/-- The production join covers precisely the processed incoming edge prefix.
The join does not update the global fact table. -/
theorem rederive_edge_join {fi : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {k : Usize} {facts facts' : opt.facts.Facts}
    {edges : alloc.vec.Vec (U32 × U32)} {result : Option witness.ValFact}
    {incoming : U32 × U32 → FullVal → Prop}
    (valid : IncomingValid fi f cfg defs k facts incoming)
    (run : opt.fold.rederive_loop0_loop0_loop0 fi facts f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs k none edges 0#usize = ok (facts', result)) :
    facts' = facts ∧ ∀ {edge value}, edge ∈ edges.val → incoming edge value →
      ∃ fact, result = some fact ∧ gamma fact (factValue value) := by
  let covers (upto : Nat) (acc : Option witness.ValFact) : Prop :=
    ∀ index < upto, ∀ edge value, edges.val[index]? = some edge → incoming edge value →
      ∃ fact, acc = some fact ∧ gamma fact (factValue value)
  unfold opt.fold.rederive_loop0_loop0_loop0 at run
  suffices known : facts' = facts ∧ covers edges.val.length result by
    refine ⟨known.1, ?_⟩
    intro edge value member entered
    obtain ⟨i, bound, selected⟩ := List.mem_iff_getElem.mp member
    exact known.2 i bound edge value (List.getElem?_eq_some_iff.mpr ⟨bound, selected⟩) entered
  refine Extracted.loop_partial _
    (fun (state : opt.facts.Facts × Option witness.ValFact × Usize) =>
      state.1 = facts ∧ state.2.2.val ≤ edges.val.length ∧ covers state.2.2.val state.2.1)
    (fun (out : opt.facts.Facts × Option witness.ValFact) =>
      out.1 = facts ∧ covers edges.val.length out.2)
    ?_ _ (show facts = facts ∧ (0#usize : Usize).val ≤ edges.val.length ∧ covers (0#usize : Usize).val none from
      ⟨rfl, by simp, by intro i bound; simp at bound⟩) _ run
  rintro ⟨current, acc, i⟩ ⟨sameFacts, bound, processed⟩
  change current = facts at sameFacts
  subst current
  constructor
  · rintro ⟨ending, acc'⟩ done
    change opt.fold.rederive_loop0_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs k edges facts acc i = ok (.done (ending, acc')) at done
    simp only [opt.fold.rederive_loop0_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i beyond
      cases Result.ok_injective done
      change ¬ i.val < edges.val.length at beyond
      have endIndex := Nat.le_antisymm bound (Nat.le_of_not_gt beyond)
      exact ⟨rfl, endIndex ▸ processed⟩
  · rintro ⟨via, merged, next⟩ advanced
    obtain ⟨rfl, inc, inside, edge, read, joined⟩ := edge_step (f := f) (cfg := cfg) advanced
    refine ⟨rfl, inc.symm ▸ Nat.succ_le_of_lt inside, ?_⟩
    intro index seen active value selected entered
    change index < next.val at seen
    rw [inc] at seen
    by_cases here : index = i.val
    · subst index
      have same : edge = active := Option.some.inj (read.symm.trans selected)
      exact extend_join valid joined (.inr (same.symm ▸ entered))
    · exact extend_join valid joined (.inl (processed index (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ seen) here) active value selected entered))


private def OptionalFactRange (fact : Option witness.ValFact) : Prop :=
  ∀ {claim : witness.ValFact}, fact = some claim → FactWellFormed claim

private theorem incoming_join_range {fi : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {k : Usize} {facts : opt.facts.Facts}
    {edge : U32 × U32} {acc next : Option witness.ValFact}
    (known : FactRowsWellFormed facts.vals) (prior : OptionalFactRange acc)
    (joined : joinEdge fi f cfg defs k facts edge acc = ok (facts, next)) :
    OptionalFactRange next := by
  unfold joinEdge at joined
  rw [bind_eq_ok] at joined
  obtain ⟨reachable, _, joined⟩ := joined
  cases reachable
  · cases Result.ok_injective joined; exact fun {_} => prior
  · simp only [ite_true, bind_eq_ok] at joined
    obtain ⟨arg, _, joined⟩ := joined
    cases arg with
    | none => cases Result.ok_injective joined; exact fun {_} => prior
    | some arg =>
      dsimp only at joined
      rw [bind_eq_ok] at joined
      obtain ⟨values, table, joined⟩ := joined
      rw [bind_eq_ok] at joined
      obtain ⟨learned, computed, joined⟩ := joined
      cases learned with
      | none =>
        simp only [bind_ok] at joined
        cases Result.ok_injective joined
        exact fun {_} => prior
      | some fact =>
        have range : FactWellFormed fact := by
          refine fold_edge_fact_range ?_ computed
          intro item present
          rw [FactsCheckProofs.deref_val] at present
          obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp present
          exact known (vector_index.mp table) read
        cases acc with
        | none =>
          simp only [bind_ok] at joined
          cases Result.ok_injective joined
          intro observed found
          cases Option.some.inj found
          exact range
        | some old =>
          change Std.bind (Std.bind (opt.facts.join fact old) (fun merged => ok (some merged)))
            (fun learned => ok (facts, learned)) = _ at joined
          simp only [bind_eq_ok] at joined
          obtain ⟨_, ⟨merged, computedJoin, recorded⟩, finish⟩ := joined
          cases Result.ok_injective recorded
          cases Result.ok_injective finish
          intro observed found
          cases Option.some.inj found
          exact join_well_formed range (prior rfl) computedJoin

theorem rederive_edge_join_ranges {fi : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {k : Usize} {facts facts' : opt.facts.Facts}
    {edges : alloc.vec.Vec (U32 × U32)} {result : Option witness.ValFact}
    (known : FactRowsWellFormed facts.vals)
    (run : opt.fold.rederive_loop0_loop0_loop0 fi facts f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs k none edges 0#usize = ok (facts', result)) :
    facts' = facts ∧ OptionalFactRange result := by
  unfold opt.fold.rederive_loop0_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (state : opt.facts.Facts × Option witness.ValFact × Usize) =>
      state.1 = facts ∧ OptionalFactRange state.2.1)
    (fun (out : opt.facts.Facts × Option witness.ValFact) =>
      out.1 = facts ∧ OptionalFactRange out.2)
    ?_ _ ⟨rfl, fun impossible => by cases impossible⟩ _ run
  rintro ⟨current, acc, i⟩ ⟨sameFacts, ranges⟩
  change current = facts at sameFacts
  subst current
  constructor
  · rintro ⟨ending, acc'⟩ done
    change opt.fold.rederive_loop0_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs k edges facts acc i = ok (.done (ending, acc')) at done
    simp only [opt.fold.rederive_loop0_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨rfl, ranges⟩
  · rintro ⟨via, merged, next⟩ advanced
    obtain ⟨rfl, _, _, edge, _, joined⟩ := edge_step (f := f) (cfg := cfg) advanced
    exact ⟨rfl, incoming_join_range known ranges joined⟩

end BeamcProofs.Opt.FullPassSound.Fold
