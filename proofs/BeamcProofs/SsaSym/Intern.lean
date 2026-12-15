import BeamcProofs.SsaSym.Arena

/-!
# Interning keeps the arena well formed

Interning a node whose operands are already in the arena returns an index whose node is
the one asked for and whose operands lie below it. The denotation of an `Op` / `Fails`
node in a well-formed arena unfolds to `evalOp` / `failsOp` of its operands' denotations.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine

/-- The operands of a node lie in the first `n` arena entries. -/
def Node.Below (n : Nat) : Node → Prop
  | .op _ a b | .fails _ a b => a < n ∧ (b = NONE ∨ b < n)
  | _ => True

theorem intern_index (ar : Arena) (n : Node) :
    (ar.intern n).2 < (ar.intern n).1.length ∧
      ((ar.intern n).2 < ar.length ∨ (ar.intern n).2 = ar.length) := by
  unfold Arena.intern
  split
  · rename_i i found
    obtain ⟨inside, _, _⟩ := List.idxOf?_eq_some_iff.mp found
    exact ⟨inside, Or.inl inside⟩
  · simp

theorem intern_wf {ar : Arena} {n : Node} (wf : ar.WF) (below : n.Below ar.length) :
    (ar.intern n).1.WF := by
  unfold Arena.intern
  split
  · exact wf
  · intro j o a b node
    by_cases inside : j < ar.length
    · rw [List.getElem?_append_left inside] at node
      exact wf j o a b node
    · have hj : j = ar.length := by
        rcases node with node | node <;>
        · have := (List.getElem?_eq_some_iff.mp node).1
          simp at this
          omega
      subst hj
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at node
      rcases node with rfl | rfl <;> exact below

/-- `⟦Op(o, a, b)⟧` in a well-formed arena. -/
theorem denote_op {ar : Arena} (E : Env) (wf : ar.WF) {i o a b : Nat}
    (node : ar[i]? = some (.op o a b)) :
    denote ar E i =
      match denote ar E a with
      | none => none
      | some va =>
        if b = NONE then evalOpX E.names o va none
        else match denote ar E b with
          | none => none
          | some vb => evalOpX E.names o va (some vb) := by
  obtain ⟨ai, bi⟩ := wf i o a b (Or.inl node)
  rw [denote.eq_def ar E i, node]
  dsimp only
  rw [if_pos ai]
  cases denote ar E a with
  | none => rfl
  | some va =>
    dsimp only
    by_cases hn : b = NONE
    · rw [if_pos hn, if_pos hn]
    · rw [if_neg hn, if_neg hn, if_pos (bi.resolve_left hn)]
      cases denote ar E b <;> rfl

/-- `⟦Fails(o, a, b)⟧` in a well-formed arena. -/
theorem denoteFails_fails {ar : Arena} (E : Env) (wf : ar.WF) {i o a b : Nat}
    (node : ar[i]? = some (.fails o a b)) :
    denoteFails ar E i =
      match denote ar E a with
      | none => none
      | some va =>
        if b = NONE then failsOpX E.names o va none
        else match denote ar E b with
          | none => none
          | some vb => failsOpX E.names o va (some vb) := by
  obtain ⟨ai, bi⟩ := wf i o a b (Or.inr node)
  unfold denoteFails
  rw [node]
  dsimp only
  rw [if_pos ai]
  cases denote ar E a with
  | none => rfl
  | some va =>
    dsimp only
    by_cases hn : b = NONE
    · rw [if_pos hn, if_pos hn]
    · rw [if_neg hn, if_neg hn, if_pos (bi.resolve_left hn)]
      cases denote ar E b <;> rfl

/-- The exception of `Fails(o, a, b)` in a well-formed arena. -/
theorem denoteFailExc_fails {ar : Arena} (E : Env) (wf : ar.WF) {i o a b : Nat}
    (node : ar[i]? = some (.fails o a b)) :
    denoteFailExc ar E i =
      match denote ar E a with
      | none => badarithExc
      | some va =>
        if b = NONE then failExc o va none
        else match denote ar E b with
          | none => badarithExc
          | some vb => failExc o va (some vb) := by
  obtain ⟨ai, bi⟩ := wf i o a b (Or.inr node)
  unfold denoteFailExc
  rw [node]
  dsimp only
  rw [if_pos ai]
  cases denote ar E a with
  | none => rfl
  | some va =>
    dsimp only
    by_cases hn : b = NONE
    · rw [if_pos hn, if_pos hn]
    · rw [if_neg hn, if_neg hn, if_pos (bi.resolve_left hn)]
      cases denote ar E b <;> rfl

end BeamcProofs.SsaSym
