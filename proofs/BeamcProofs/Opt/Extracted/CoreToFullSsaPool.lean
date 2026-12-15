import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0

/-!
**The literal pool converts** (the literal-move switch, `LiftHopF0Reference.LiteralsLinked`). A pool
whose every node names only earlier nodes, pairs a map's keys with as many values, keeps a
bitstring within its bytes and holds no native record (`PoolNodeOk`, the narrow check's
`first_wide_pool_node`) converts entry by entry: every entry of `literalTable` is a value.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open private literalNode from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- A pool node at index `k` the narrow check accepts: its children are earlier nodes, a map has
as many keys as values, a bitstring fits its bytes, and it is not a native record. -/
def PoolNodeOk : ssa.LitNode → Nat → Prop
  | .Tuple ids, k => ∀ id ∈ ids.val, id.val < k
  | .Cons head tail, k => head.val < k ∧ tail.val < k
  | .Map keys values, k => keys.val.length = values.val.length ∧ (∀ id ∈ keys.val, id.val < k) ∧
      ∀ id ∈ values.val, id.val < k
  | .Binary bytes size, _ => size.val ≤ bytes.val.length * 8
  | .NativeRecord _ _ _ _ _, _ => False
  | _, _ => True

/-- Every entry of `values` is a value. -/
def AllValues (values : Array (Option FullVal)) : Prop :=
  ∀ j, j < values.size → ∃ v, values[j]? = some (some v)

private theorem child_some {values : Array (Option FullVal)} (all : AllValues values) {id : U32}
    (below : id.val < values.size) : (values[id.val]?.join).isSome := by
  obtain ⟨v, hv⟩ := all id.val below
  simp [hv]

private theorem bind_mapM_some {α β γ : Type} {xs : List α} (G : α → Option β) (k : List β → γ)
    (all : ∀ x ∈ xs, (G x).isSome) : ∃ v, (do let r ← xs.mapM G; return k r : Option γ) = some v := by
  obtain ⟨ys, hys⟩ := mapM_isSome all
  exact ⟨k ys, by simp [hys]⟩

/-- A node the narrow check accepts converts once the entries before it are values. -/
theorem literalNode_some (records : List ssa.SsaRecordDef) {values : Array (Option FullVal)}
    (all : AllValues values) {node : ssa.LitNode} (ok : PoolNodeOk node values.size) :
    ∃ v, literalNode records values node = some v := by
  cases node with
  | Tuple ids =>
    dsimp only [literalNode]
    exact bind_mapM_some _ FullVal.tuple (fun id mem => child_some all (ok id mem))
  | Cons head tail =>
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (child_some all ok.1)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (child_some all ok.2)
    exact ⟨_, by simp [literalNode, hh, ht]⟩
  | Map keys values' =>
    obtain ⟨lengths, keysBelow, valuesBelow⟩ := ok
    dsimp only [literalNode]
    rw [if_neg (by simp [lengths])]
    refine bind_mapM_some _ FullVal.map (fun kv mem => ?_)
    obtain ⟨a, b⟩ := kv
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (child_some all (keysBelow _ (List.of_mem_zip mem).1))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (child_some all (valuesBelow _ (List.of_mem_zip mem).2))
    simp [hx, hy]
  | Binary bytes size =>
    have fits : 0 + size.val ≤
        (BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)).bits.length := by
      simp only [BitSlice.length_ofBytes, List.length_map]
      have : size.val ≤ bytes.val.length * 8 := ok
      omega
    exact ⟨_, by simp [literalNode, BitSlice.extract, fits]⟩
  | NativeRecord _ _ _ _ _ => exact absurd ok (by simp [PoolNodeOk])
  | Small n => exact ⟨_, by simp [literalNode]⟩
  | BigInt negative bytes => exact ⟨_, by simp [literalNode]⟩
  | Atom id => exact ⟨_, by simp [literalNode]⟩
  | Nil => exact ⟨_, by simp [literalNode]⟩
  | FloatBits bits => exact ⟨_, by simp [literalNode]⟩
  | ExternalFun m n arity => exact ⟨_, by simp [literalNode]⟩

private theorem fold_values (records : List ssa.SsaRecordDef) :
    ∀ (nodes : List ssa.LitNode) (values : Array (Option FullVal)), AllValues values →
      (∀ i (hi : i < nodes.length), PoolNodeOk nodes[i] (values.size + i)) →
      AllValues (nodes.foldl (fun es node => es.push (literalNode records es node)) values)
  | [], values, all, _ => all
  | node :: rest, values, all, ok => by
    simp only [List.foldl_cons]
    apply fold_values records rest
    · obtain ⟨v, hv⟩ := literalNode_some records all (by simpa using ok 0 (by simp))
      intro j hj
      rw [Array.size_push] at hj
      rcases Nat.lt_or_ge j values.size with lt | ge
      · obtain ⟨w, hw⟩ := all j lt
        exact ⟨w, by rw [Array.getElem?_push_lt lt]; exact hw⟩
      · have : j = values.size := by omega
        subst this
        exact ⟨v, by rw [Array.getElem?_push_size, hv]⟩
    · intro i hi
      have := ok (i + 1) (by simp; omega)
      simpa [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using this

/-- **The pool converts.** Every entry of the literal table of a program whose pool nodes all pass
the narrow check is a value. -/
theorem literalTable_values {p : ssa.SsaProgram}
    (ok : ∀ k (hk : k < p.literals.val.length), PoolNodeOk p.literals.val[k] k) :
    ∀ k, k < p.literals.val.length → ∃ v, (programLink p).literal k = some v := by
  intro k hk
  have all : AllValues (literalTable p) :=
    fold_values p.records.val p.literals.val #[] (fun j hj => by simp at hj)
      (fun i hi => by simpa using ok i hi)
  obtain ⟨v, hv⟩ := all k (by rw [literalTable_size]; exact hk)
  exact ⟨v, by simp [programLink, hv]⟩

end BeamcProofs.Opt.Extracted.CoreToFullSsa
