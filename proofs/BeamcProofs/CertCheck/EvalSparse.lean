import BeamcProofs.CertCheck.Eval

/-!
# Large constant tables under `cbv`

The extracted checker allocates two tables that a closed evaluation must not write out: `Arena::new`'s 1024 hash slots
and the 16385 words of the bitmaps of `arena_facts_ok` and `val_keys_distinct`. Under the rules of this file a `resize`
of an empty vector to more than 256 entries evaluates to `sparse n d kvs`: `n` entries equal to `d`, and the writes made
to them. `cbv` does not unfold it; reading, writing and measuring it are rules of their own.
-/

namespace BeamcProofs.CertCheck.EvalSparse

open Aeneas Aeneas.Std Result

/-- The value at `i` after the writes `kvs`, the latest first. -/
def look {α : Type} (d : α) : List (Nat × α) → Nat → α
  | [], _ => d
  | (k, x) :: t, i => if k = i then x else look d t i

/-- `n` entries equal to `d`, after the writes `kvs`. -/
def sparse {α : Type} (n : Nat) (d : α) (kvs : List (Nat × α)) : List α := (List.range n).map (look d kvs)

/-- `Slice.index_usize` on the list. -/
def lget {α : Type} (l : List α) (i : Nat) : Result α :=
  match l[i]? with
  | none => fail .arrayOutOfBounds
  | some x => ok x

/-- `Slice.set` on the list. -/
def lset {α : Type} (l : List α) (i : Nat) (x : α) : List α := l.set i x

/-- `l` followed by copies of `x` up to `n` entries: sparse when they are many and `l` is empty. -/
def pad {α : Type} (l : List α) (n : Nat) (x : α) : List α :=
  if l.length = 0 then if 256 < n then sparse n x [] else List.replicate n x else l.resize n x

@[scoped cbv_eval] theorem sparse_length {α : Type} (n : Nat) (d : α) (kvs : List (Nat × α)) :
    (sparse n d kvs).length = n := by simp [sparse]

@[scoped cbv_eval] theorem lget_sparse {α : Type} (n : Nat) (d : α) (kvs : List (Nat × α)) (i : Nat) :
    lget (sparse n d kvs) i = if i < n then ok (look d kvs i) else fail .arrayOutOfBounds := by
  unfold lget sparse
  by_cases h : i < n <;> simp [h]

@[scoped cbv_eval] theorem lset_sparse {α : Type} (n : Nat) (d : α) (kvs : List (Nat × α)) (i : Nat) (x : α) :
    lset (sparse n d kvs) i x = sparse n d ((i, x) :: kvs) := by
  unfold lset sparse
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n <;> by_cases e : i = j <;> simp [List.getElem?_set, hj, e, look]

theorem sparse_nil {α : Type} (n : Nat) (d : α) : sparse n d [] = List.replicate n d := by
  unfold sparse
  apply List.ext_getElem?
  intro j
  by_cases h : j < n <;> simp [h, look, List.getElem?_replicate]

theorem pad_eq {α : Type} (l : List α) (n : Nat) (x : α) : pad l n x = l.resize n x := by
  unfold pad
  split
  · rename_i h
    obtain rfl := List.length_eq_zero_iff.mp h
    have e : ([] : List α).resize n x = List.replicate n x := by simp [List.resize]
    rw [e]
    split
    · exact sparse_nil n x
    · rfl
  · rfl

/-! ## List operations on literal lists

`cbv`'s equations walk a literal list, one rewriting step per entry, at every read, write and measure of it. These
procedures give the result in one step, proved by `rfl`. -/

section
open Lean Meta Lean.Meta.Tactic.Cbv

/-- The literal list of the entries `xs`; `nil` and `cons` as in the list they come from. -/
private def mkList (u : Level) (α : Expr) (xs : _root_.Array Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [u]) α x t) (mkApp (mkConst ``List.nil [u]) α)

scoped cbv_simproc cbv_eval literalLength (List.length _) := fun e => do
  let_expr List.length _ l := e | return .rfl
  let some xs := getListLitElems l | return .rfl
  let r ← Sym.share (mkNatLit xs.size)
  return .step r (← Sym.mkEqRefl r)

scoped cbv_simproc cbv_eval literalGet (lget _ _) := fun e => do
  let_expr lget α l i := e | return .rfl
  let some xs := getListLitElems l | return .rfl
  let some i := Sym.getNatValue? i | return .rfl
  let some x := xs[i]? | return .rfl
  let r ← Sym.share (mkApp2 (mkConst ``Result.ok [Level.zero]) α x)
  return .step r (← Sym.mkEqRefl r)

scoped cbv_simproc cbv_eval literalSet (lset _ _ _) := fun e => do
  let_expr lset α l i x := e | return .rfl
  let some xs := getListLitElems l | return .rfl
  let some i := Sym.getNatValue? i | return .rfl
  let r ← Sym.share (mkList Level.zero α (xs.setIfInBounds i x))
  return .step r (← Sym.mkEqRefl r)

scoped cbv_simproc cbv_eval literalConcat (List.concat _ _) := fun e => do
  let_expr List.concat α l x := e | return .rfl
  let some xs := getListLitElems l | return .rfl
  let r ← Sym.share (mkList e.getAppFn.constLevels!.head! α (xs.push x))
  return .step r (← Sym.mkEqRefl r)

scoped cbv_simproc cbv_eval literalLook (look _ _ _) := fun e => do
  let_expr look _ d kvs i := e | return .rfl
  let some kvs := getListLitElems kvs | return .rfl
  let some i := Sym.getNatValue? i | return .rfl
  let mut r := d
  for kv in kvs do
    let_expr Prod.mk _ _ k x := kv | return .rfl
    let some k := Sym.getNatValue? k | return .rfl
    if k = i then r := x; break
  return .step r (← Sym.mkEqRefl r)

end

-- `Slice.from` stays folded: unfolding it converts its list to a `ListN`, which matches on `sparse`.
attribute [scoped cbv_opaque] sparse Slice.from Slice.index_usize Slice.set alloc.vec.Vec.resize
attribute [scoped cbv_eval] Slice.from_val

@[scoped cbv_eval] theorem evalIndex {α : Type} (v : Slice α) (i : Usize) :
    Slice.index_usize v i = lget v.val i.val := rfl

@[scoped cbv_eval] theorem evalSet {α : Type} (v : Slice α) (i : Usize) (x : α) :
    Slice.set v i x = Slice.from (lset v.val i.val x) (by
      have h := v.length_ineq
      simpa [lset] using h) := rfl

@[scoped cbv_eval] theorem evalResize {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α) (n : Usize)
    (x : α) :
    alloc.vec.Vec.resize inst v n x =
      if n.val < v.val.length then ok (alloc.vec.Vec.from (v.val.resize n.val x) (by scalar_tac))
      else Aeneas.Std.bind (inst.clone x) (fun y =>
        ok (alloc.vec.Vec.from (pad v.val n.val y) (by rw [pad_eq]; scalar_tac))) := by
  unfold alloc.vec.Vec.resize
  simp only [pad_eq]
  rfl

/-! ## Slices without the proof of their bound

A slice's value holds a proof that its list is short enough. Under `cbv` that proof carries the whole evaluation of the
list, and the kernel checks it again wherever the slice goes. `sl` is the slice without it. A file that evaluates long
runs adds `from_sl` to its rules; a result that contains a slice is then in terms of `sl`. -/

/-- The slice of the entries `l`, empty when `l` is too long. -/
def sl {α : Type} (l : List α) : Slice α := if h : l.length ≤ Usize.max then Slice.from l h else Slice.new α

theorem from_sl {α : Type} (l : List α) (h : l.length ≤ Usize.max) : Slice.from l h = sl l := by simp [sl, h]

attribute [scoped cbv_opaque] sl

@[scoped cbv_eval] theorem sl_val {α : Type} (l : List α) :
    (sl l).val = if l.length ≤ 4294967295 then l else if l.length ≤ Usize.max then l else [] := by
  have m : 4294967295 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  unfold sl
  by_cases h : l.length ≤ Usize.max
  · simp [h]
  · have : ¬ l.length ≤ 4294967295 := fun c => h (c.trans m)
    simp [h, this]

end BeamcProofs.CertCheck.EvalSparse
