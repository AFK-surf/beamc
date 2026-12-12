import BeamcProofs.Opt.FullPassSound.Fold.ConstantTransfer
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Spec Extracted
open FactsProofs (gamma)

local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private theorem lookup_node {α β : Type} (build : Array β → α → β)
    {items : List α} {base : Array β} {index : Nat} {item : α}
    (found : items[index]? = some item) :
    ∃ earlier, (items.foldl (fun acc node => acc.push (build acc node)) base)[base.size + index]? =
      some (build earlier item) := by
  have preservation (nodes : List α) (acc : Array β) (i : Nat) (inside : i < acc.size) :
      (nodes.foldl (fun state node => state.push (build state node)) acc)[i]? = acc[i]? := by
    induction nodes generalizing acc with
    | nil => rfl
    | cons head tail ih =>
      rw [List.foldl_cons, ih _ (by simpa [Array.size_push] using Nat.lt_succ_of_lt inside)]
      rw [Array.getElem?_eq_getElem inside]
      exact Array.getElem?_push_lt inside
  induction items generalizing base index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      cases Option.some.inj found
      simp only [List.foldl_cons, Nat.add_zero]
      rw [preservation _ _ _ (by simp)]
      exact ⟨base, by simp⟩
    | succ earlier =>
      obtain ⟨values, selection⟩ := ih (base := base.push (build base head)) (by exact found)
      refine ⟨values, ?_⟩
      simp only [Array.size_push] at selection
      have same : base.size + 1 + earlier = base.size + (earlier + 1) := by omega
      simpa only [List.foldl_cons, same] using selection

/-- A float literal's decoded bits do not depend on earlier literal slots. -/
theorem reference_float_literal_table {p : ssa.SsaProgram} {id : U32} {bits : U64}
    (found : p.literals.val[id.val]? = some (.FloatBits bits)) :
    (CoreToFullSsa.literalTable p)[id.val]? = some (some (.floatBits (UInt64.ofNat bits.val))) := by
  obtain ⟨earlier, decoded⟩ := lookup_node ((coreLowering% literalNode) p.records.val) (base := #[]) found
  have value : (coreLowering% literalNode) p.records.val earlier (.FloatBits bits) =
      some (.floatBits (UInt64.ofNat bits.val)) := rfl
  rw [value] at decoded
  simpa only [CoreToFullSsa.literalTable, Array.size_empty, Nat.zero_add] using decoded

/-- `tuple_fact len` claims the arity `len` exactly when it fits the `u32` field, and no fact
otherwise; either way it holds of a tuple with `len` members. -/
theorem tuple_fact_sound {len : Usize} {fact : witness.ValFact} {n : Nat}
    (produced : opt.facts.tuple_fact len = ok fact) (width : n = len.val) :
    gamma fact (FactsProofs.V.tuple n) ∧ FactWellFormed fact := by
  unfold opt.facts.tuple_fact at produced
  simp only [lift, bind_ok] at produced
  split at produced
  · rename_i fits
    cases Result.ok_injective produced
    have castVal : ∀ a : U32, (UScalar.cast .Usize a).val = a.val :=
      fun a => UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have maxVal : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
      rw [castVal]
      first | rfl | decide | simp [core.num.U32.MAX, U32.rMax]
    have bound : len.val < 2 ^ 32 := by
      have below : len.val ≤ (UScalar.cast .Usize core.num.U32.MAX).val := fits
      omega
    refine ⟨?_, trivial⟩
    change n = (UScalar.cast .U32 len).val
    rw [width, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa using bound)]
  · cases Result.ok_injective produced
    exact ⟨trivial, trivial⟩

private theorem literal_node_fact {core : ssa.SsaProgram} {id : U32} {node : ssa.LitNode}
    {learned : witness.ValFact} {value : FullVal}
    (found : core.literals.val[id.val]? = some node)
    (actual : (CoreToFullSsa.literalTable core)[id.val]? = some (some value))
    (transfer : opt.facts.lit_fact core.literals.deref id = ok learned) :
    gamma learned (factValue value) ∧ FactWellFormed learned := by
  obtain ⟨earlier, interpreted⟩ := lookup_node ((coreLowering% literalNode) core.records.val)
    (base := #[]) found
  unfold CoreToFullSsa.literalTable at actual
  simp only [Array.size_empty, Nat.zero_add] at interpreted
  have lowered := Option.some.inj (interpreted.symm.trans actual)
  unfold opt.facts.lit_fact at transfer
  simp only [lift, bind_ok] at transfer
  split at transfer
  · cases Result.ok_injective transfer
    exact ⟨trivial, trivial⟩
  rw [bind_eq_ok] at transfer
  obtain ⟨read, fetch, transfer⟩ := transfer
  have inRange : (UScalar.cast .Usize id).val < core.literals.deref.val.length := by
    simpa only [cast_usize, FactsCheckProofs.deref_val] using (List.getElem?_eq_some_iff.mp found).1
  have spec := Slice.index_usize_spec core.literals.deref (UScalar.cast .Usize id) inRange
  rw [fetch, WP.spec_ok] at spec
  have actualRead : core.literals.val[id.val]? = some read := by
    have h : core.literals.deref.val[(UScalar.cast .Usize id).val]? = some read := by
      rw [List.getElem?_eq_getElem inRange, ← spec]
    simpa only [FactsCheckProofs.deref_val, cast_usize] using h
  cases Option.some.inj (actualRead.symm.trans found)
  cases node <;> try (cases Result.ok_injective transfer; exact ⟨trivial, trivial⟩)
  case Small integer =>
    rw [bind_eq_ok] at transfer
    obtain ⟨fromSmall, produced, transfer⟩ := transfer
    cases fromSmall with
    | none =>
      cases Result.ok_injective transfer
      exact ⟨trivial, trivial⟩
    | some small =>
      have format := produced_small_well_formed produced
      have spec := FactsProofs.small_spec integer integer
      rw [produced, WP.spec_ok] at spec
      have same := (spec small rfl).1
      have term : value = .int integer.val := (Option.some.inj lowered).symm
      cases Result.ok_injective transfer
      rw [same, term]
      exact ⟨⟨le_refl _, le_refl _⟩, same ▸ format⟩
  case Atom atom =>
    have term : value = .atom atom.val := (Option.some.inj lowered).symm
    cases Result.ok_injective transfer
    rw [term]
    exact ⟨rfl, trivial⟩
  case Nil =>
    have term : value = .nil := (Option.some.inj lowered).symm
    cases Result.ok_injective transfer
    rw [term]
    exact ⟨trivial, trivial⟩
  case FloatBits bits =>
    have term : value = .floatBits (UInt64.ofNat bits.val) := (Option.some.inj lowered).symm
    cases Result.ok_injective transfer
    rw [term]
    exact ⟨trivial, trivial⟩
  case Tuple elements =>
    change Option.bind (elements.val.mapM fun id : U32 => earlier[id.val]?.join) (fun values => some (FullVal.tuple values)) = some value at lowered
    obtain ⟨members, children, result⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj result
    have sameLength := (List.mapM_eq_some_iff_forall₂.mp children).length_eq
    exact tuple_fact_sound transfer (by rw [alloc.vec.Vec.len_val, ← sameLength])

/-- A literal read through the real reference table realizes the exact
fact inferred by the production literal transfer. -/
theorem reference_literal_fact {core : ssa.SsaProgram} {id : U32} {value : FullVal} {learned : witness.ValFact}
    (actual : (CoreToFullSsa.literalTable core)[id.val]? = some (some value))
    (transfer : opt.facts.lit_fact core.literals.deref id = ok learned) :
    gamma learned (factValue value) ∧ FactWellFormed learned := by
  have inTable := Array.getElem?_eq_some_iff.mp actual
  have inside : id.val < core.literals.val.length := by
    simpa only [CoreToFullSsa.literalTable_size] using inTable.1
  exact literal_node_fact (List.getElem?_eq_getElem inside) actual transfer

end BeamcProofs.Opt.FullPassSound.Fold
