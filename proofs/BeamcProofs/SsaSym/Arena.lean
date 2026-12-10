import BeamcProofs.SsaSym.Denote

/-!
# Group 0: arena bookkeeping

Interning only appends, and appending keeps the denotation of every existing node, so a
client can carry symbols across `instr_sym` calls.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine

theorem intern_prefix (ar : Arena) (n : Node) : ar <+: (ar.intern n).1 := by
  unfold Arena.intern
  split
  · exact List.prefix_refl ar
  · exact List.prefix_append ar [n]

theorem intern_get (ar : Arena) (n : Node) : (ar.intern n).1[(ar.intern n).2]? = some n := by
  unfold Arena.intern
  split
  · rename_i i found
    obtain ⟨inside, at_i, _⟩ := List.idxOf?_eq_some_iff.mp found
    simp [List.getElem?_eq_getElem inside, at_i]
  · simp

theorem getElem?_of_prefix {ar ar' : Arena} (pre : ar <+: ar') {i : Nat}
    (inside : i < ar.length) : ar'[i]? = ar[i]? := by
  obtain ⟨rest, rfl⟩ := pre
  exact List.getElem?_append_left inside

/-- Interning keeps the denotation of every existing node. -/
theorem denote_prefix {ar ar' : Arena} (E : Env) (pre : ar <+: ar') :
    ∀ i, i < ar.length → denote ar' E i = denote ar E i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro inside
    rw [denote.eq_def ar' E i, denote.eq_def ar E i, getElem?_of_prefix pre inside]
    cases ar[i]? with
    | none => rfl
    | some n =>
      cases n with
      | op o a b =>
        dsimp only
        by_cases ha : a < i
        · rw [if_pos ha, if_pos ha, ih a ha (by omega)]
          cases denote ar E a with
          | none => rfl
          | some va =>
            dsimp only
            by_cases hn : b = NONE
            · rw [if_pos hn, if_pos hn]
            · rw [if_neg hn, if_neg hn]
              by_cases hb : b < i
              · rw [if_pos hb, if_pos hb, ih b hb (by omega)]
              · rw [if_neg hb, if_neg hb]
        · rw [if_neg ha, if_neg ha]
      | _ => rfl

theorem denoteFails_prefix {ar ar' : Arena} (E : Env) (pre : ar <+: ar') {i : Nat}
    (inside : i < ar.length) : denoteFails ar' E i = denoteFails ar E i := by
  unfold denoteFails
  rw [getElem?_of_prefix pre inside]
  cases ar[i]? with
  | none => rfl
  | some n =>
    cases n with
    | fails o a b =>
      dsimp only
      by_cases ha : a < i
      · rw [if_pos ha, if_pos ha, denote_prefix E pre a (by omega)]
        cases denote ar E a with
        | none => rfl
        | some va =>
          dsimp only
          by_cases hn : b = NONE
          · rw [if_pos hn, if_pos hn]
          · rw [if_neg hn, if_neg hn]
            by_cases hb : b < i
            · rw [if_pos hb, if_pos hb, denote_prefix E pre b (by omega)]
            · rw [if_neg hb, if_neg hb]
      · rw [if_neg ha, if_neg ha]
    | _ => rfl

end BeamcProofs.SsaSym
