import BeamcCore.LowerRt.Shape
import BeamcProofs.Sim.MachToIsa.Effects
import BeamcProofs.Sim.SsaToMach.CycleReductions

namespace BeamcProofs.Sim.SsaToMach.LowerRtShape

open Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok cast_usize add1_ok)
open BeamcProofs.Opt.Extracted (loop_partial)

private theorem reject_ne_success {msg : Str} {α : Type} (onError : CompileError → α)
    {x : α} (different : ∀ e, onError e ≠ x) :
    (do let e ← lower_rt.err msg; ok (onError e)) ≠ ok x := by
  intro missed
  obtain ⟨problem, _, returned⟩ := (bind_eq_ok _ _ _).mp missed
  exact different problem (Result.ok_injective returned)

/-- The extracted structural verifier accepts an edge precisely when its
target exists and has as many parameters as the edge provides. -/
theorem check_edge_true {f : ssa.SsaFunction} {target : U32} {arity : Usize} :
    lower_rt.check_edge f target arity = ok true ↔
      ∃ block, f.blocks.val[target.val]? = some block ∧ block.params.val.length = arity.val := by
  unfold lower_rt.check_edge
  simp only [lift, bind_ok]
  split
  · rename_i outside
    change f.blocks.val.length ≤ (UScalar.cast .Usize target).val at outside
    rw [cast_usize] at outside
    simp [List.getElem?_eq_none outside]
  · rename_i inside
    have bounded : target.val < f.blocks.val.length := by
      change ¬ f.blocks.val.length ≤ (UScalar.cast .Usize target).val at inside
      rw [cast_usize] at inside
      omega
    have indexed := Sim.vec_index_at f.blocks (UScalar.cast .Usize target) f.blocks.val[target.val]
      (by rw [cast_usize]; exact List.getElem?_eq_getElem bounded)
    rw [indexed, bind_ok, List.getElem?_eq_getElem bounded]
    simp only [Result.ok.injEq, decide_eq_true_eq, Option.some.injEq]
    constructor
    · intro equal
      exact ⟨_, rfl, congrArg UScalar.val equal⟩
    · rintro ⟨_, rfl, equal⟩
      exact UScalar.eq_of_val_eq equal

private theorem verify_block_id {f : ssa.SsaFunction} {index : Usize} {counts result : Slice U8}
    (accepted : lower_rt.verify_block_shape f index counts = ok (.Ok (), result)) :
    ∀ block, f.blocks.val[index.val]? = some block → block.id.val = index.val := by
  unfold lower_rt.verify_block_shape at accepted
  obtain ⟨block, indexed, rest⟩ := (bind_eq_ok _ _ _).mp accepted
  obtain ⟨inside, row⟩ := vidx_ok _ _ _ indexed
  simp only [lift, bind_ok] at rest
  split at rest
  · rename_i same
    have id : block.id.val = index.val := by
      have h := congrArg UScalar.val same
      simpa [cast_usize] using h
    intro candidate found
    rw [List.getElem?_eq_getElem inside, ← row] at found
    exact Option.some.inj found ▸ id
  · exfalso
    exact reject_ne_success (fun err => (core.result.Result.Err err, counts))
      (fun _ equal => by cases congrArg Prod.fst equal) rest


/-- Every block visited by the extracted structural verifier has its index
as its identifier. Successful completion visits the entire block vector. -/
theorem function_block_ids {f : ssa.SsaFunction}
    (accepted : lower_rt.verify_function_shape f = ok (.Ok ())) :
    ∀ (i : Nat) (block : ssa.SsaBlock), f.blocks.val[i]? = some block → block.id.val = i := by
  unfold lower_rt.verify_function_shape at accepted
  obtain ⟨i, _, body⟩ := (bind_eq_ok _ _ _).mp accepted
  split at body
  · obtain ⟨initial, _, loops⟩ := (bind_eq_ok _ _ _).mp body
    let I (cursor : Nat) :=
      ∀ i < cursor, ∀ block, f.blocks.val[i]? = some block → block.id.val = i
    unfold lower_rt.verify_function_shape_loop0 at loops
    refine loop_partial _ (fun (_, i) => I i.val)
      (fun out => out = .Ok () → ∀ (i : Nat) (block : ssa.SsaBlock), f.blocks.val[i]? = some block → block.id.val = i)
      ?_ _ ?_ _ loops rfl
    · rintro ⟨counts, cursor⟩ scanned
      constructor
      · intro out finished result
        simp only [lower_rt.verify_function_shape_loop0.body] at finished
        split at finished
        · simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at finished
          obtain ⟨⟨verdict, _⟩, _, returned⟩ := (bind_eq_ok _ _ _).mp finished
          cases verdict with
          | Ok value =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok] at returned
          | Err err =>
            cases result
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at returned
        · rename_i complete
          intro i block row
          have found := Sim.getSome_lt row
          change ¬ cursor.val < f.blocks.val.length at complete
          exact scanned i (by omega) block row
      · rintro ⟨nextCounts, next⟩ stepped
        simp only [lower_rt.verify_function_shape_loop0.body] at stepped
        split at stepped
        · simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at stepped
          obtain ⟨⟨verdict, stored⟩, checkedBlock, returned⟩ := (bind_eq_ok _ _ _).mp stepped
          cases verdict with
          | Ok value =>
            cases value
            dsimp only at returned
            simp [core.result.Result.Insts.CoreOpsTry.branch] at returned
            obtain ⟨i, increment, doneStep⟩ := (bind_eq_ok _ _ _).mp returned
            have position := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok_injective doneStep))
            change i = next at position
            subst i
            have nextIndex := add1_ok _ _ increment
            intro j earlier block row
            by_cases old : j < cursor.val
            · exact scanned j old block row
            · have here : j = cursor.val := by omega
              subst j
              exact verify_block_id checkedBlock block row
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at returned
        · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
          split at stepped
          · simp [bind_eq_ok] at stepped
          · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
            split at stepped <;> simp [bind_eq_ok] at stepped
    · intro i below
      change i < 0 at below
      omega
  · exact (reject_ne_success (fun err => core.result.Result.Err err)
      (fun _ impossible => by cases impossible) body).elim
  · exact (reject_ne_success (fun err => core.result.Result.Err err)
      (fun _ impossible => by cases impossible) body).elim

/-- An accepted function's block count fits the reduction verifier's
vertex bound because every block index is stored as a U32 identifier. -/
theorem function_vertex_bound {f : ssa.SsaFunction}
    (accepted : lower_rt.verify_function_shape f = ok (.Ok ())) :
    f.blocks.val.length ≤ UScalar.max .U32 + 1 := by
  by_contra! exceeds
  let i := UScalar.max .U32 + 1
  have inside : i < f.blocks.val.length := exceeds
  have id := function_block_ids accepted i f.blocks.val[i] (List.getElem?_eq_getElem inside)
  have bound : f.blocks.val[i].id.val ≤ UScalar.max .U32 := by scalar_tac
  omega

end BeamcProofs.Sim.SsaToMach.LowerRtShape
