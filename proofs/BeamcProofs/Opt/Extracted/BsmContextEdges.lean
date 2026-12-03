import BeamcProofs.Opt.Extracted.BsmContextSeeds

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (read_row open_row)

def IsContext (marks : Contexts) (v : ssa.ValId) : Prop :=
  marks.val[v.val]? = some true

def ClosedIncoming (f : ssa.SsaFunction) (marks : Contexts) (p : Usize) (group : Incoming) : Prop :=
  group.val ≠ [] ∧
    ∀ (i : Nat) pred arm, group.val[i]? = some (pred, arm) →
      ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧ IsContext marks v

theorem not_empty {α : Type} {v : alloc.vec.Vec α}
    (run : alloc.vec.Vec.is_empty v = ok false) : v.val ≠ [] := by
  intro nil
  have same := Result.ok_injective run
  simp [alloc.vec.Vec.length, nil] at same

private theorem check_incoming {f : ssa.SsaFunction} {marks : Contexts} {b p : Usize}
    {edges : Predecessors} {group : Incoming} {ready : Bool}
    (atGroup : edges.val[b.val]? = some group)
    (run : opt.bsm.ctx_values_loop1_loop0_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types marks b edges p ready 0#usize = ok true) :
    ready = true ∧ ∀ (i : Nat) pred arm, group.val[i]? = some (pred, arm) →
      ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧ IsContext marks v := by
  let checked (n : Nat) := ∀ i pred arm, i < n → group.val[i]? = some (pred, arm) →
    ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧ IsContext marks v
  unfold opt.bsm.ctx_values_loop1_loop0_loop0_loop0 at run
  refine loop_partial _ (fun (valid, i) => valid = true → ready = true ∧ checked i.val)
    (fun valid => valid = true → ready = true ∧ ∀ i pred arm, group.val[i]? = some (pred, arm) →
      ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧ IsContext marks v)
    ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨valid, i⟩ prior
  constructor
  · intro out stop good
    simp only [opt.bsm.ctx_values_loop1_loop0_loop0_loop0.body, lift, bind_ok] at stop
    obtain ⟨es, read, stop⟩ := (bind_eq_ok _ _ _).mp stop
    cases Option.some.inj ((read_row read).symm.trans atGroup)
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      obtain ⟨initial, checkedBefore⟩ := prior good
      refine ⟨initial, fun j pred arm atEdge => checkedBefore j pred arm ?_ atEdge⟩
      have bound := (List.getElem?_eq_some_iff.mp atEdge).1
      have finish : group.val.length ≤ i.val := by simpa using outside
      omega
  · rintro ⟨flag, next⟩ step good
    subst flag
    simp only [opt.bsm.ctx_values_loop1_loop0_loop0_loop0.body, lift, bind_ok] at step
    obtain ⟨es, read, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Option.some.inj ((read_row read).symm.trans atGroup)
    split at step
    · obtain ⟨⟨pred, otherArm⟩, edge1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨otherPred, arm⟩, edge2, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Option.some.inj ((read_row edge1).symm.trans (read_row edge2))
      obtain ⟨arg, atArg, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, stayed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      cases arg with
      | none => cases Result.ok_injective stayed
      | some v =>
        obtain ⟨marked, atMark, stayed⟩ := (bind_eq_ok _ _ _).mp stayed
        cases marked <;> simp only [Bool.false_eq_true, ↓reduceIte] at stayed
        · cases Result.ok_injective stayed
        · obtain ⟨initial, checkedBefore⟩ := prior (Result.ok_injective stayed)
          refine ⟨initial, fun j pred' arm' within atEdge => ?_⟩
          by_cases old : j < i.val
          · exact checkedBefore j pred' arm' old atEdge
          · have same : j = i.val := by have := add1_ok _ _ inc; omega
            subst j
            cases Option.some.inj ((read_row edge2).symm.trans atEdge)
            have mark := read_row atMark
            rw [cast_usize] at mark
            exact ⟨v, atArg, mark⟩
    · cases Result.ok_injective step

def Subset (after before : Contexts) : Prop :=
  ∀ (i : Nat), after.val[i]? = some true → before.val[i]? = some true

def CheckedParameter (f : ssa.SsaFunction) (marks : Contexts) (edges : Predecessors)
    (b : Usize) (params : Specret.Values) (p : Usize) : Prop :=
  ∀ v group, params.val[p.val]? = some v → IsContext marks v →
    edges.val[b.val]? = some group → ClosedIncoming f marks p group

private theorem cleared_subset {marks : Contexts} {slot : Usize} {old : Bool} {put}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) marks slot = ok (old, put)) :
    Subset (put false) marks := by
  obtain ⟨atSlot, rfl⟩ := open_row opened
  intro i marked
  rw [alloc.vec.Vec.set_val_eq] at marked
  by_cases same : i = slot.val
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atSlot).1] at marked
    cases Option.some.inj marked
  · rwa [List.getElem?_set_ne (Ne.symm same)] at marked

private theorem parameter_step {f : ssa.SsaFunction} {marks after : Contexts} {edges : Predecessors}
    {b p q : Usize} {params : Specret.Values} {changed flag : Bool}
    (run : opt.bsm.ctx_values_loop1_loop0_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types b edges params marks changed p = ok (.cont (after, flag, q))) :
    Subset after marks ∧ q.val = p.val + 1 ∧
      (flag = false → after = marks ∧ changed = false ∧ CheckedParameter f marks edges b params p) := by
  simp only [opt.bsm.ctx_values_loop1_loop0_loop0.body, lift, bind_ok] at run
  split at run
  · obtain ⟨value, atValue, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨marked, atMark, run⟩ := (bind_eq_ok _ _ _).mp run
    cases marked <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      refine ⟨fun _ a => a, add1_ok _ _ inc, fun stable => ⟨rfl, stable, ?_⟩⟩
      intro v _ found known
      cases Option.some.inj ((read_row atValue).symm.trans found)
      have bit := read_row atMark
      rw [cast_usize] at bit
      rw [IsContext, bit] at known
      cases Option.some.inj known
    · obtain ⟨es, atGroup, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨empty, isEmpty, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨valid, scan, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, pair, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      cases valid <;> simp only [Bool.false_eq_true, ↓reduceIte] at pair
      · obtain ⟨⟨_, put⟩, opened, pair⟩ := (bind_eq_ok _ _ _).mp pair
        cases Result.ok_injective pair
        exact ⟨cleared_subset opened, add1_ok _ _ inc, fun impossible => by cases impossible⟩
      · cases Result.ok_injective pair
        refine ⟨fun _ a => a, add1_ok _ _ inc, fun stable => ⟨rfl, stable, ?_⟩⟩
        intro _ group _ _ fromEdges
        cases Option.some.inj ((read_row atGroup).symm.trans fromEdges)
        obtain ⟨nonempty, all⟩ := check_incoming fromEdges scan
        cases empty
        · exact ⟨not_empty isEmpty, all⟩
        · contradiction
  · cases Result.ok_injective run

def CheckedBlock (f : ssa.SsaFunction) (marks : Contexts) (edges : Predecessors)
    (b : Usize) (params : Specret.Values) : Prop :=
  ∀ p, p < params.len → CheckedParameter f marks edges b params p

theorem scan_parameters {f : ssa.SsaFunction} {input output : Contexts} {edges : Predecessors}
    {b : Usize} {params : Specret.Values} {changed flag : Bool}
    (run : opt.bsm.ctx_values_loop1_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types input b edges changed params 0#usize = ok (output, flag)) :
    Subset output input ∧ (flag = false → output = input ∧ changed = false ∧ CheckedBlock f input edges b params) := by
  let checked (k : Usize) := ∀ p : Usize, p < k → CheckedParameter f input edges b params p
  unfold opt.bsm.ctx_values_loop1_loop0_loop0 at run
  refine loop_partial _ (fun (marks, touched, k) => Subset marks input ∧
      (touched = false → marks = input ∧ changed = false ∧ checked k))
    (fun (marks, touched) => Subset marks input ∧
      (touched = false → marks = input ∧ changed = false ∧ CheckedBlock f input edges b params))
    ?_ _ ⟨fun _ a => a, fun stable => ⟨rfl, stable, by simp [checked]⟩⟩ _ run
  rintro ⟨marks, touched, k⟩ prior
  constructor
  · rintro ⟨out, stable⟩ stop
    simp only [opt.bsm.ctx_values_loop1_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      refine ⟨prior.1, fun unchanged => ?_⟩
      obtain ⟨same, untouched, all⟩ := prior.2 unchanged
      exact ⟨same, untouched, fun p inside => all p (lt_of_lt_of_le inside (le_of_not_gt outside))⟩
  · rintro ⟨out, stable, next⟩ step
    obtain ⟨subset, inc, unchanged⟩ := parameter_step step
    refine ⟨fun i a => prior.1 i (subset i a), fun noChange => ?_⟩
    obtain ⟨rfl, oldFlag, current⟩ := unchanged noChange
    obtain ⟨rfl, beforeFlag, all⟩ := prior.2 oldFlag
    refine ⟨rfl, beforeFlag, fun p inside => ?_⟩
    by_cases earlier : p < k
    · exact all p earlier
    · have bounds : ¬ p.val < k.val ∧ p.val < next.val := ⟨earlier, inside⟩
      have same : p = k := UScalar.eq_of_val_eq (by omega)
      exact same ▸ current

end BeamcProofs.Opt.Extracted.Bsm
