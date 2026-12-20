import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-!
# Leaf literals of the program link (`READ-LEAF-LINK`)

`CoreToFullSsa.literalTable` translates the literal arena in index order, each node through the
private `literalNode`, which reads earlier slots only for compound nodes. A leaf node (`Small`,
`BigInt`, `FloatBits`) therefore has the same linked value wherever it sits in the arena: these
lemmas give `(programLink p).literal i` from `p.literals.val[i]?` alone.

Kept in their own module so that `CoreToFullSsa.lean`, which most of the proof tree imports, is
unchanged.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-- Pushing in order never changes a slot that is already there. -/
private theorem foldl_push_prefix {α β : Type} (g : Array β → α → β) (l : List α)
    (init : Array β) {j : Nat} (hj : j < init.size) :
    (l.foldl (fun acc x => acc.push (g acc x)) init)[j]? = init[j]? := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih (init.push (g init x)) (by simp; omega)]
    simp [Array.getElem?_push, Nat.ne_of_lt hj]

/-- Slot `init.size + i` holds the image of the list's `i`-th element under the slots before it. -/
private theorem foldl_push_getElem {α β : Type} (g : Array β → α → β) (l : List α)
    (init : Array β) {i : Nat} {a : α} (h : l[i]? = some a) :
    ∃ pre : Array β, (l.foldl (fun acc x => acc.push (g acc x)) init)[init.size + i]? =
      some (g pre a) := by
  induction l generalizing init i with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨init, ?_⟩
      rw [Nat.add_zero, foldl_push_prefix g xs _ (by simp)]
      simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨pre, hp⟩ := ih (init.push (g init x)) h
      refine ⟨pre, ?_⟩
      simpa [Array.size_push, Nat.add_assoc, Nat.add_comm 1 k] using hp

/-- A slot whose node `g` maps to `b` whatever the earlier slots are. -/
private theorem foldl_push_leaf {α β : Type} (g : Array β → α → β) (l : List α) {i : Nat}
    {a : α} {b : β} (h : l[i]? = some a) (leaf : ∀ pre, g pre a = b) :
    (l.foldl (fun acc x => acc.push (g acc x)) #[])[i]? = some b := by
  obtain ⟨pre, hp⟩ := foldl_push_getElem g l #[] h
  simpa [leaf] using hp

theorem programLink_literal_small {p : ssa.SsaProgram} {i : Nat} {n : I64}
    (h : p.literals.val[i]? = some (.Small n)) :
    (programLink (funIndex := none) p).literal i = some (.int n.val) := by
  simp only [programLink, literalTable]
  rw [foldl_push_leaf _ _ h (b := some (.int n.val)) (fun _ => rfl)]
  rfl

theorem programLink_literal_bigInt {p : ssa.SsaProgram} {i : Nat} {negative : Bool}
    {bytes : alloc.vec.Vec U8} (h : p.literals.val[i]? = some (.BigInt negative bytes)) :
    (programLink (funIndex := none) p).literal i = some (.int
      (let magnitude : Int := (bytes.val.foldr (fun byte total => total * 256 + byte.val) 0 : Nat)
       if negative then -magnitude else magnitude)) := by
  simp only [programLink, literalTable]
  rw [foldl_push_leaf _ _ h (b := some (.int
      (let magnitude : Int := (bytes.val.foldr (fun byte total => total * 256 + byte.val) 0 : Nat)
       if negative then -magnitude else magnitude))) (fun _ => rfl)]
  rfl

theorem programLink_literal_floatBits {p : ssa.SsaProgram} {i : Nat} {bits : U64}
    (h : p.literals.val[i]? = some (.FloatBits bits)) :
    (programLink (funIndex := none) p).literal i = some (.floatBits (UInt64.ofNat bits.val)) := by
  simp only [programLink, literalTable]
  rw [foldl_push_leaf _ _ h (b := some (.floatBits (UInt64.ofNat bits.val))) (fun _ => rfl)]
  rfl


/-! ### Every slot (`READ-IMM-LINK`, literals)

`literalNodeSpec` restates the private `literalNode` (`literalTable_eq` checks they agree by
`rfl`), so compound nodes can be read outside `CoreToFullSsa.lean`. -/

/-- The private `CoreToFullSsa.literalNode`, restated. -/
def literalNodeSpec (records : List ssa.SsaRecordDef) (earlier : Array (Option FullVal)) :
    ssa.LitNode → Option FullVal :=
  let child := fun id : U32 => earlier[id.val]?.join
  fun node => do
    match node with
    | .Small n => return .int n.val
    | .BigInt negative bytes =>
      let magnitude : Nat := bytes.val.foldr (fun byte total => total * 256 + byte.val) 0
      let value : Int := magnitude
      return .int (if negative then -value else value)
    | .Atom id => return .atom id.val
    | .Nil => return .nil
    | .FloatBits bits => return .floatBits (UInt64.ofNat bits.val)
    | .Tuple ids => return .tuple (← ids.val.mapM child)
    | .Cons head tail => return .cons (← child head) (← child tail)
    | .Binary bytes size =>
      let bits := BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)
      return .bitstring (← bits.extract 0 size.val)
    | .Map keys values =>
      if keys.val.length ≠ values.val.length then none else
      return .map (FullVal.canonPairs (← (keys.val.zip values.val).mapM fun (key, value) => do
        return (← child key, ← child value)))
    | .ExternalFun m n arity => return .fn (.exported m.val n.val arity.val) []
    | .NativeRecord m n _ names values =>
      let layout ← records.find? fun r => r.mod_atom == m && r.name_atom == n
      if names.val.length ≠ values.val.length then
        none
      else
        let fields ← (names.val.zip values.val).mapM fun (fieldId, value) => do
          return (fieldId.val, ← child value)
        let visibility := if layout.exported then RecordVisibility.exportedFields else .privateFields
        return .record m.val n.val visibility fields

theorem literalTable_eq (p : ssa.SsaProgram) :
    literalTable p =
      p.literals.val.foldl (fun values node => values.push (literalNodeSpec p.records.val values node)) #[] :=
  rfl

/-- Slot `init.size + i` is the list's `i`-th element mapped under the slots before it, which the
fold keeps. -/
private theorem foldl_push_slot {α β : Type} (g : Array β → α → β) (l : List α)
    (init : Array β) {i : Nat} {a : α} (h : l[i]? = some a) :
    ∃ pre : Array β, pre.size = init.size + i ∧
      (∀ j < pre.size, (l.foldl (fun acc x => acc.push (g acc x)) init)[j]? = pre[j]?) ∧
      (l.foldl (fun acc x => acc.push (g acc x)) init)[init.size + i]? = some (g pre a) := by
  induction l generalizing init i with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨init, by simp, fun j hj => ?_, ?_⟩
      · rw [foldl_push_prefix g xs _ (by simp; omega)]
        simp [Array.getElem?_push, Nat.ne_of_lt hj]
      · rw [Nat.add_zero, foldl_push_prefix g xs _ (by simp)]
        simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨pre, size, agree, slot⟩ := ih (init.push (g init x)) h
      refine ⟨pre, by simp [size]; omega, agree, ?_⟩
      simpa [Array.size_push, Nat.add_assoc, Nat.add_comm 1 k] using slot

/-- **Slot `i` of the link**: node `i` translated against the slots before it. -/
theorem programLink_literal_slot {p : ssa.SsaProgram} {i : Nat} {node : ssa.LitNode}
    (h : p.literals.val[i]? = some node) :
    ∃ pre : Array (Option FullVal), pre.size = i ∧
      (∀ j < i, pre[j]?.join = (programLink (funIndex := none) p).literal j) ∧
      (programLink (funIndex := none) p).literal i = literalNodeSpec p.records.val pre node := by
  obtain ⟨pre, size, agree, slot⟩ :=
    foldl_push_slot (fun values node => literalNodeSpec p.records.val values node) p.literals.val #[] h
  simp only [Array.size_empty, Nat.zero_add] at size slot
  refine ⟨pre, size, fun j hj => ?_, ?_⟩
  · simp only [programLink, literalTable_eq]
    rw [agree j (by omega)]
  · simp only [programLink, literalTable_eq]
    rw [slot]
    rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsa
