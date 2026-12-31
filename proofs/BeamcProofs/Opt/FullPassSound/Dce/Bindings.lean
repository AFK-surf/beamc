import BeamcProofs.Opt.FullPassSound.Dce.ParameterSweep

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullSsa
open Extracted.CoreToFullSsa (slot slot_injective operand edge blockPc)
open Extracted.InstDce (selectArguments)

local elab "instDceLemma%" helper:ident : term => do
  let mod := `BeamcProofs.Opt.Extracted.InstDce
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore mod (mod.append helper.getId))

private abbrev selectArguments_cons := instDceLemma% selectArguments_cons

/-- A FullSSA register is kept when its CoreSSA value is marked live. -/
noncomputable def liveSlot (live : opt.util.BitSet) (entry : List ssa.ValId) (reg : Nat) : Bool := by
  classical
  exact decide (∃ value : ssa.ValId, slot entry value = reg ∧ bmem live value.val = true)

theorem liveSlot_value (live : opt.util.BitSet) (entry : List ssa.ValId) (value : ssa.ValId) :
    liveSlot live entry (slot entry value) = bmem live value.val := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [liveSlot, decide_eq_true_eq]
  constructor
  · rintro ⟨other, same, active⟩
    exact slot_injective _ same ▸ active
  · exact fun active => ⟨value, rfl, active⟩

theorem numbered_args {term : ssa.SsaTerm} {arm : U32} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (numbered : (arm, target, args) ∈ referenceArms term) :
    armArguments term arm = some args.val := by
  cases term <;> simp [referenceArms] at numbered
  · obtain ⟨rfl, _, rfl⟩ := numbered
    simp [armArguments]
  · have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, ssa.TERM_ARM_ELSE, ssa.TERM_ARM_THEN]
    rcases numbered with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp [armArguments]
    · simp [armArguments, distinct]

private theorem selected_zip (keep : ssa.ValId → Bool) (params args : List ssa.ValId)
    (arity : params.length = args.length) :
    let kept := selectArguments args (params.map keep) args.length
    (params.filter keep).length = kept.length ∧
      (params.filter keep).zip kept = (params.zip args).filter (fun pair => keep pair.1) := by
  induction params generalizing args with
  | nil =>
    have empty : args = [] := List.length_eq_zero_iff.mp arity.symm
    subst args
    exact ⟨rfl, rfl⟩
  | cons param rest ih =>
    cases args with
    | nil => simp at arity
    | cons arg restArgs =>
      have inside : rest.length = restArgs.length := by simpa using arity
      obtain ⟨width, bindings⟩ := ih restArgs inside
      dsimp only at width bindings ⊢
      simp only [List.length_cons, List.map_cons, selectArguments_cons, List.zip_cons_cons]
      cases marked : keep param <;> simp [marked, width, bindings]

theorem zip_coordinates {params args : List ssa.ValId} {pair : ssa.ValId × ssa.ValId}
    (present : pair ∈ params.zip args) :
    ∃ index : Nat, params[index]? = some pair.1 ∧ args[index]? = some pair.2 := by
  induction params generalizing args with
  | nil => simp at present
  | cons param rest ih =>
    cases args with
    | nil => simp at present
    | cons arg next =>
      simp only [List.zip_cons_cons, List.mem_cons] at present
      rcases present with rfl | later
      · exact ⟨0, rfl, rfl⟩
      · obtain ⟨index, left, right⟩ := ih later
        exact ⟨index + 1, left, right⟩

private theorem zip_identity (keep : ssa.ValId → Bool) (params args : List ssa.ValId)
    (all : ∀ value ∈ params, keep value = true) :
    (params.zip args).filter (fun pair => keep pair.1) = params.zip args := by
  apply List.filter_eq_self.mpr
  intro pair present
  obtain ⟨_, index, _⟩ := zip_coordinates present
  exact all pair.1 (List.mem_of_getElem? index)

theorem lower_edge_at {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dest : ssa.BlockId} {args : List ssa.ValId} {row : ssa.SsaBlock} {actual : Edge}
    (read : f.blocks.val[dest.val]? = some row)
    (lowered : edge f base entry dest args = some actual) :
    row.params.val.length = args.length ∧ actual = ⟨blockPc f base dest.val,
      (row.params.val.zip args).map (fun (p, a) => (slot entry p, operand entry a))⟩ := by
  simp only [edge, read] at lowered
  change (if row.params.val.length = args.length then some _ else none) = some actual at lowered
  split at lowered
  · rename_i arity
    exact ⟨arity, (Option.some.inj lowered).symm⟩
  · cases lowered

/-- The actual optimized edge uses the original binding order with dead
destination parameters and their matching arguments removed. -/
theorem lower_filtered_edge {source target : ssa.SsaFunction} (selection : Selection source target)
    (fit : source.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ source.blocks.val, noSwitch block.term)
    (query : NormalArm source) {base relocated : Nat} {entry : List ssa.ValId}
    {actual : Edge} (lowered : edge source base entry query.dest query.args.val = some actual)
    {args : List ssa.ValId} (atArgs : argumentsAt target.blocks query.pred query.arm = some args) :
    edge target relocated entry query.dest args = some ⟨blockPc target relocated query.dest.val,
      actual.arguments.filter (fun pair => liveSlot selection.live entry pair.1)⟩ := by
  obtain ⟨arity, orig⟩ := lower_edge_at query.destAt lowered
  let live := fun id : ssa.ValId => bmem selection.live id.val
  obtain ⟨row, found, _, params⟩ := selection.row query.destAt
  have before : argumentsAt source.blocks query.pred query.arm = some query.args.val := by
    simp only [argumentsAt, query.predAt, Option.bind_some, numbered_args query.listed]
  have argsEq := (parameter_sweep selection fit supported).2 query
  rw [before, atArgs] at argsEq
  have pairing :
      row.params.val.length = args.length ∧
      row.params.val.zip args = (query.destination.params.val.zip query.args.val).filter
        (fun pair => live pair.1) := by
    by_cases selected : query.dest.val ≠ 0 ∧ usesMask selection.live query
    · have keep := selected_zip live query.destination.params.val query.args.val arity
      have sameArgs := Option.some.inj (argsEq.trans (ite_eq_left selected))
      rw [sameArgs, params, ite_eq_right selected.1]
      exact keep
    · have sameArgs := Option.some.inj (argsEq.trans (ite_eq_right selected))
      have all : ∀ value ∈ query.destination.params.val, live value = true := by
        intro value present
        by_cases abi : query.dest.val = 0
        · have input := Option.some.inj ((abi ▸ query.destAt).symm.trans selection.entryAt)
          exact (selection.exactLive _).mpr (.seed (.inr ⟨value, input ▸ present, rfl⟩))
        · cases marked : live value
          · exact (selected ⟨abi, List.any_eq_true.mpr ⟨value, present, by simpa [live] using marked⟩⟩).elim
          · rfl
      have kept : row.params.val = query.destination.params.val := by
        rw [params, List.filter_eq_self.mpr all]
        split <;> rfl
      rw [sameArgs, kept, zip_identity _ _ _ all]
      exact ⟨arity, rfl⟩
  simp only [edge, found, orig]
  change (if row.params.val.length = args.length then some _ else none) = _
  rw [ite_eq_left pairing.1, pairing.2, List.filter_map]
  have same : ((fun pair : Nat × Operand => liveSlot selection.live entry pair.1) ∘
      fun x : ssa.ValId × ssa.ValId => (slot entry x.1, operand entry x.2)) =
        (fun pair => live pair.1) := funext fun pair => liveSlot_value _ _ pair.1
  rw [same]

end BeamcProofs.Opt.FullPassSound.Dce
