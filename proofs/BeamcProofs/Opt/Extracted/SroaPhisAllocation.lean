import BeamcProofs.Opt.Extracted.SroaPhisProduction

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Functions Values open_row written_row)

private theorem new_parameter {f q : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize}
    {value : ssa.ValId} (run : opt.rewrite.new_val f facts fi .Term .Any = ok (value, q, next)) :
    value = UScalar.cast .U32 f.val_types.len ∧
      q.val_types.val = f.val_types.val ++ [.Term] ∧ q = { f with val_types := q.val_types } := by
  simp only [opt.rewrite.new_val, lift, bind_ok] at run
  obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨rfl, push_ok _ _ _ pushed, rfl⟩

/-- The allocation loop appends one boxed value and one fresh parameter
per element, without changing any executable code or signature. -/
theorem allocation {fi : Usize} {arity : U32}
    {before after : Functions} {facts next : opt.facts.Facts} {initial fresh : Values}
    {original : ssa.SsaFunction} (originalAt : before.val[fi.val]? = some original)
    (run : opt.sroa.sroa_phis_loop0_loop1 before fi facts arity initial 0#u32 = ok (after, next, fresh)) :
    fresh.val.length = initial.val.length + arity.val ∧
    ∃ grown, after.val[fi.val]? = some grown ∧ grown = { original with val_types := grown.val_types } ∧
      grown.val_types.val = original.val_types.val ++ List.replicate arity.val .Term := by
  unfold opt.sroa.sroa_phis_loop0_loop1 at run
  let invariant (functions : Functions) (parameters : Values) (n : Nat) : Prop :=
    parameters.val.length = initial.val.length + n ∧
    ∃ current, functions.val[fi.val]? = some current ∧
      current = { original with val_types := current.val_types } ∧
      current.val_types.val = original.val_types.val ++ List.replicate n .Term
  refine loop_partial _ (fun (functions, _, parameters, i) => i.val ≤ arity.val ∧ invariant functions parameters i.val)
    (fun (functions, _, parameters) => invariant functions parameters arity.val)
    ?_ _ ⟨Nat.zero_le _, by simp [invariant, originalAt]⟩ _ run
  rintro ⟨rows, known, parameters, i⟩ ⟨bounded, prior⟩
  constructor
  · rintro ⟨result, known', fresh⟩ stop
    simp only [opt.sroa.sroa_phis_loop0_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i finished
      cases Result.ok_injective stop
      have complete : i.val = arity.val := le_antisymm bounded (by simpa using finished)
      exact complete ▸ prior
  · rintro ⟨result, known', fresh, j⟩ step
    simp only [opt.sroa.sroa_phis_loop0_loop1.body] at step
    split at step
    · rename_i within
      obtain ⟨⟨current, put⟩, loaded, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨value, grown, known'⟩, allocated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨length, previous, prevAt, kept, types⟩ := prior
      have same := Option.some.inj ((open_row loaded).1.symm.trans prevAt)
      subst previous
      obtain ⟨_, appended, preserved⟩ := new_parameter allocated
      have increment : j.val = i.val + 1 := by
        have spec := UScalar.add_equiv i 1#u32
        rw [advanced] at spec
        simp at spec
        exact spec.2.1
      have inside : i.val < arity.val := within
      refine ⟨by omega, ?_, grown, written_row loaded, ?_, ?_⟩
      · rw [push_ok _ _ _ pushed, List.length_append, length, increment]
        simp [Nat.add_assoc]
      · rw [preserved, kept]
      · rw [appended, types, increment, List.replicate_succ', List.append_assoc]
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.SroaPhis
