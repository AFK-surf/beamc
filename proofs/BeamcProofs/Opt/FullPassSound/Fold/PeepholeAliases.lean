import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProduction
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedSubstitution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok cast_usize sidx_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Spec FullSsa
open Gvn

/-- Peephole's scan-time path follows the actual table, including when
the bounded chase stops before the fixed point. -/
theorem peephole_substitution_path {aliases : Slice ssa.ValId} {start result : ssa.ValId}
    (run : opt.fold.subst1 aliases start = ok result) : AliasPath aliases start result := by
  unfold opt.fold.subst1 at run
  rw [bind_eq_ok] at run
  obtain ⟨resolved, run, done⟩ := run
  cases Result.ok_injective done
  unfold opt.fold.subst1_loop at run
  refine Extracted.loop_partial _ (fun (current, _) => AliasPath aliases start current)
    (AliasPath aliases start) ?_ _ (.refl start) _ run
  rintro ⟨current, steps⟩ prior
  constructor
  · intro result doneAt
    simp only [opt.fold.subst1_loop.body, lift, bind_ok] at doneAt
    split at doneAt
    · rw [bind_eq_ok] at doneAt
      obtain ⟨found, _, doneAt⟩ := doneAt
      rw [bind_eq_ok] at doneAt
      obtain ⟨different, _, doneAt⟩ := doneAt
      cases different
      · have same : current = result := by simpa using doneAt
        exact same ▸ prior
      · simp only [↓reduceIte] at doneAt
        split at doneAt
        · simp [bind_eq_ok] at doneAt
        · have same : current = result := by simpa using doneAt
          exact same ▸ prior
    · have same : current = result := by simpa using doneAt
      exact same ▸ prior
  · intro next step
    simp only [opt.fold.subst1_loop.body, lift, bind_ok] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨found, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨different, _, step⟩ := step
      cases different
      · simp at step
      · simp only [↓reduceIte] at step
        split at step
        · rw [bind_eq_ok] at step
          obtain ⟨nextValue, read, step⟩ := step
          rw [bind_eq_ok] at step
          obtain ⟨advanced, _, step⟩ := step
          simp at step
          subst next
          obtain ⟨inside, atValue⟩ := sidx_ok _ _ _ read
          have known := (List.getElem?_eq_getElem inside).trans (congrArg some atValue.symm)
          exact .extend prior (by simpa only [cast_usize] using known)
        · simp at step
    · simp at step

theorem scoped_peephole_chase {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {aliases : Slice ssa.ValId} {start result : ssa.ValId}
    (sound : ScopedAliases code runtime aliases) (run : opt.fold.subst1 aliases start = ok result) :
    f.val_types.val[start.val]? = f.val_types.val[result.val]? ∧ ReferenceValueAlias code runtime start result := by
  have path := peephole_substitution_path run
  clear run
  induction path with
  | refl => exact ⟨rfl, .refl _⟩
  | extend _ found ih =>
    have edge := sound _ _ found
    exact ⟨ih.1.trans edge.1, ih.2.trans edge.2⟩

/-- A rewrite of an original slot updates one cell. Synthesized
instructions' slots are added at the end by the production sweep. -/
theorem peephole_set_old_alias {initial final : alloc.vec.Vec ssa.ValId} {sourceId targetId : ssa.ValId}
    (bounded : sourceId.val < initial.val.length)
    (run : opt.fold.subst_set initial sourceId targetId = ok final) :
    final = initial.set (UScalar.cast .Usize sourceId) targetId := by
  simp only [opt.fold.subst_set, lift, bind_ok] at run
  have existing : ¬ (UScalar.cast .Usize sourceId) ≥ initial.len := by
    change ¬ initial.val.length ≤ (UScalar.cast .Usize sourceId).val
    rw [cast_usize]
    omega
  rw [ite_eq_right existing, bind_eq_ok] at run
  obtain ⟨⟨value, write⟩, indexed, result⟩ := run
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
  exact (Result.ok_injective result).symm

/-- Completing the production substitution table preserves the old
entries and writes identity entries for the freshly allocated IDs. -/
theorem peephole_complete_aliases {types : alloc.vec.Vec ssa.ValType}
    {initial final : alloc.vec.Vec ssa.ValId}
    (fits : types.val.length ≤ 2 ^ 32)
    (within : initial.val.length ≤ types.val.length)
    (run : opt.fold.peephole_loop1 types initial initial.len = ok final) :
    final.val.length = types.val.length ∧
      (∀ i < initial.val.length, final.val[i]? = initial.val[i]?) ∧
      (∀ i, initial.val.length ≤ i → i < final.val.length →
        ∃ id : ssa.ValId, final.val[i]? = some id ∧ id.val = i) := by
  let unchanged (current : alloc.vec.Vec ssa.ValId) :=
    (∀ i < initial.val.length, current.val[i]? = initial.val[i]?) ∧
    (∀ i, initial.val.length ≤ i → i < current.val.length →
      ∃ id : ssa.ValId, current.val[i]? = some id ∧ id.val = i)
  unfold opt.fold.peephole_loop1 at run
  refine Extracted.loop_partial _
    (fun (table, cursor) => table.val.length = cursor.val ∧ initial.val.length ≤ table.val.length ∧
      table.val.length ≤ types.val.length ∧ unchanged table)
    (fun table => table.val.length = types.val.length ∧ unchanged table) ?_ _
    ⟨rfl, Nat.le_refl _, within, fun _ _ => rfl, by intro i lo hi; omega⟩ _ run
  rintro ⟨table, cursor⟩ ⟨atCursor, includesOld, bounded, old, identities⟩
  constructor
  · intro result done
    simp only [opt.fold.peephole_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i stop
      change ¬ cursor.val < types.val.length at stop
      cases Result.ok_injective done
      exact ⟨Nat.le_antisymm bounded (atCursor ▸ Nat.le_of_not_gt stop), old, identities⟩
  · rintro ⟨result, next⟩ step
    simp only [opt.fold.peephole_loop1.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rename_i active
    change cursor.val < types.val.length at active
    simp only [lift, bind_ok, bind_eq_ok] at step
    obtain ⟨newTable, pushed, nextIndex, advance, step⟩ := step
    cases Result.ok_injective step
    have items := push_ok _ _ _ pushed
    have indexed : (UScalar.cast .U32 cursor).val = cursor.val := by
      have below : cursor.val < 2 ^ 32 := active.trans_le fits
      scalar_tac
    have count : result.val.length = table.val.length + 1 := by
      rw [items, List.length_append]
      rfl
    refine ⟨?_, by omega, by omega, ?_, ?_⟩
    · rw [count, atCursor, add1_ok _ _ advance]
    · intro i before
      rw [items, List.getElem?_append_left (before.trans_le includesOld)]
      exact old i before
    · intro i fresh inside
      by_cases earlier : i < table.val.length
      · obtain ⟨id, source, bound⟩ := identities i fresh earlier
        exact ⟨id, by rw [items, List.getElem?_append_left earlier, source], bound⟩
      · have position : i = table.val.length := by omega
        subst i
        refine ⟨_, ?_, indexed.trans atCursor.symm⟩
        rw [items, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl

/-- The completed and resolved production table preserves every known
denotation supplied by the instruction scan, including newly added slots. -/
theorem PeepholeExecution.resolved_denotation {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    {Value : Type} (meaning : Nat → Option Value)
    (fits : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (bounded : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (known : ∀ index representative, run.rawSubstitution.val[index]? = some representative →
      ∀ value, meaning index = some value → meaning representative.val = some value) :
    ∀ index representative, run.resolved.val[index]? = some representative →
      ∀ value, meaning index = some value → meaning representative.val = some value := by
  obtain ⟨_, old, added⟩ := peephole_complete_aliases fits bounded run.fillsTail
  have completed (index : Nat) (representative : ssa.ValId)
      (found : run.completed.slice.val[index]? = some representative) :
      ∀ value, meaning index = some value → meaning representative.val = some value := by
    change run.completed.val[index]? = some representative at found
    by_cases pastSlot : index < run.rawSubstitution.val.length
    · rw [old index pastSlot] at found
      exact known index representative found
    · obtain ⟨id, stored, same⟩ := added index (Nat.le_of_not_gt pastSlot)
        (List.getElem?_eq_some_iff.mp found).1
      rw [Option.some.inj (found.symm.trans stored), same]
      exact fun _ value => value
  exact production_resolve_subst_defined meaning completed (production_apply_substitution run.applied).1

end BeamcProofs.Opt.FullPassSound.Fold
