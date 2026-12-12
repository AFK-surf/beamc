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
    (programLink p).literal i = some (.int n.val) := by
  simp only [programLink, literalTable]
  rw [foldl_push_leaf _ _ h (b := some (.int n.val)) (fun _ => rfl)]
  rfl

theorem programLink_literal_bigInt {p : ssa.SsaProgram} {i : Nat} {negative : Bool}
    {bytes : alloc.vec.Vec U8} (h : p.literals.val[i]? = some (.BigInt negative bytes)) :
    (programLink p).literal i = some (.int
      (let magnitude : Int := (bytes.val.foldr (fun byte total => total * 256 + byte.val) 0 : Nat)
       if negative then -magnitude else magnitude)) := by
  simp only [programLink, literalTable]
  rw [foldl_push_leaf _ _ h (b := some (.int
      (let magnitude : Int := (bytes.val.foldr (fun byte total => total * 256 + byte.val) 0 : Nat)
       if negative then -magnitude else magnitude))) (fun _ => rfl)]
  rfl

theorem programLink_literal_floatBits {p : ssa.SsaProgram} {i : Nat} {bits : U64}
    (h : p.literals.val[i]? = some (.FloatBits bits)) :
    (programLink p).literal i = some (.floatBits (UInt64.ofNat bits.val)) := by
  simp only [programLink, literalTable]
  rw [foldl_push_leaf _ _ h (b := some (.floatBits (UInt64.ofNat bits.val))) (fun _ => rfl)]
  rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsa
