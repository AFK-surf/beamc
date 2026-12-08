import BeamcProofs.Opt.Extracted.SroaPosScope
/-
  Position dominance across one call edit.

  An edited position stands for one canonical caller position: the kept
  instruction at that count of kept ones, or the terminator (`CallEdit.Canon`).
  Each edge of the edited caller lifts to a caller walk from the canonical
  position of its source to that of its destination, through positions
  right after dropped projections (`CallEdit.lift_edge`). So every edited
  path lifts to a caller path, and a caller position that is no such dropped
  position is visited only where its edited image is (`CallEdit.lift_path`).
  Hence dominance by a caller definition site carries to its image
  (`CallEdit.pdom`), and reachability carries back (`CallEdit.preach`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations PathAvoids)
open MergeBlocksPreds (sideExit armTargets)

theorem keptBefore_succ {α : Type} (keep : α → Bool) {xs : List α} {j : Nat} {x : α} (at_ : xs[j]? = some x) :
    keptBefore keep xs (j + 1) = keptBefore keep xs j + (if keep x then 1 else 0) := by
  unfold keptBefore
  rw [List.take_add_one, at_]
  simp [List.filter_append, List.filter_cons]
  split <;> simp

theorem keptBefore_length {α : Type} (keep : α → Bool) (xs : List α) :
    keptBefore keep xs xs.length = (xs.filter keep).length := by
  simp [keptBefore]

theorem keptBefore_lt_length {α : Type} (keep : α → Bool) {xs : List α} {k : Nat} {x : α} (at_ : xs[k]? = some x)
    (kept : keep x = true) : keptBefore keep xs k < (xs.filter keep).length :=
  (List.getElem?_eq_some_iff.mp (filter_at keep at_ kept)).1

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

theorem CallEdit.source_length (edit : CallEdit before after gi fi wid arity tuple) (j : Nat)
    (original : ssa.SsaBlock) : (edit.source j original).length = original.instrs.val.length := by
  unfold CallEdit.source
  split <;> simp

/-- The canonical caller position of an edited position. -/
def CallEdit.Canon (edit : CallEdit before after gi fi wid arity tuple) (u u' : Pos) : Prop :=
  u.1 = u'.1 ∧ ∃ original, edit.caller.blocks.val[u.1]? = some original ∧
    ((∃ x, (edit.source u.1 original)[u.2]? = some x ∧ KeptBy tuple x = true ∧
        keptBefore (KeptBy tuple) (edit.source u.1 original) u.2 = u'.2) ∨
      (u.2 = original.instrs.val.length ∧ u'.2 = ((edit.source u.1 original).filter (KeptBy tuple)).length))

/-- The edited image of a caller position. -/
def CallEdit.Image (edit : CallEdit before after gi fi wid arity tuple) (p p' : Pos) : Prop :=
  p.1 = p'.1 ∧ ∃ original, edit.caller.blocks.val[p.1]? = some original ∧
    keptBefore (KeptBy tuple) (edit.source p.1 original) p.2 = p'.2

/-- A caller position right after a dropped projection. -/
def CallEdit.DroppedPos (edit : CallEdit before after gi fi wid arity tuple) (p : Pos) : Prop :=
  ∃ original x, edit.caller.blocks.val[p.1]? = some original ∧ 1 ≤ p.2 ∧
    (edit.source p.1 original)[p.2 - 1]? = some x ∧ KeptBy tuple x = false

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.image_unique {p p₁ p₂ : Pos} (first : edit.Image p p₁) (second : edit.Image p p₂) : p₁ = p₂ := by
  obtain ⟨row₁, original, at₁, count₁⟩ := first
  obtain ⟨row₂, original', at₂, count₂⟩ := second
  rw [at₁] at at₂
  cases Option.some.inj at₂
  exact Prod.ext (row₁.symm.trans row₂) (count₁.symm.trans count₂)

theorem CallEdit.canon_unique {u v u' : Pos} (first : edit.Canon u u') (second : edit.Canon v u') : u = v := by
  obtain ⟨row₁, original, at₁, case₁⟩ := first
  obtain ⟨row₂, original', at₂, case₂⟩ := second
  have rows : u.1 = v.1 := row₁.trans row₂.symm
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only at rows
  subst rows
  rw [at₁] at at₂
  cases Option.some.inj at₂
  have length := edit.source_length u1 original
  refine Prod.ext rfl ?_
  simp only at case₁ case₂ ⊢
  rcases case₁ with ⟨x, atX, keptX, countX⟩ | ⟨atEnd, ends⟩ <;>
    rcases case₂ with ⟨y, atY, keptY, countY⟩ | ⟨atEnd', ends'⟩
  · by_contra different
    rcases Nat.lt_or_gt_of_ne different with lt | gt
    · have := keptBefore_lt (KeptBy tuple) lt atX keptX
      omega
    · have := keptBefore_lt (KeptBy tuple) gt atY keptY
      omega
  · have := keptBefore_lt_length (KeptBy tuple) atX keptX
    omega
  · have := keptBefore_lt_length (KeptBy tuple) atY keptY
    omega
  · omega

/-- From any position of a caller row, the fallthrough edges reach the
canonical position of its image through positions after dropped
projections. -/
theorem CallEdit.skip {b : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[b]? = some original)
    {j : Nat} (within : j ≤ original.instrs.val.length) :
    ∃ k, edit.Canon (b, k) (b, keptBefore (KeptBy tuple) (edit.source b original) j) ∧
      Relation.ReflTransGen (fun x y => PosEdge edit.caller x y ∧ edit.DroppedPos y) (b, j) (b, k) := by
  have length := edit.source_length b original
  induction hgap : original.instrs.val.length - j generalizing j with
  | zero =>
    have atEnd : j = original.instrs.val.length := by omega
    subst atEnd
    refine ⟨original.instrs.val.length, ⟨rfl, original, at_, .inr ⟨rfl, ?_⟩⟩, .refl⟩
    simp only
    rw [← length, keptBefore_length]
  | succ gap ih =>
    have inside : j < (edit.source b original).length := by omega
    obtain ⟨x, atX⟩ : ∃ x, (edit.source b original)[j]? = some x := ⟨_, List.getElem?_eq_getElem inside⟩
    by_cases kept : KeptBy tuple x = true
    · exact ⟨j, ⟨rfl, original, at_, .inl ⟨x, atX, kept, rfl⟩⟩, .refl⟩
    · obtain ⟨k, canon, path⟩ := ih (j := j + 1) (by omega) (by omega)
      rw [keptBefore_succ _ atX] at canon
      simp only [kept, Bool.false_eq_true, ite_false, Nat.add_zero] at canon
      refine ⟨k, canon, Relation.ReflTransGen.head ⟨⟨original, at_, .inl ⟨by omega, rfl⟩⟩, ?_⟩ path⟩
      exact ⟨original, x, at_, by simp, by simpa using atX, by simpa using kept⟩

/-- The caller's instruction at a kept position of the redirected row: the
same instruction, or the call the redirected call replaced. -/
theorem CallEdit.caller_instr {b k : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[b]? = some original)
    {x : ssa.SsaInstr} (atX : (edit.source b original)[k]? = some x) :
    ∃ xc, original.instrs.val[k]? = some xc ∧ (xc = x ∨ (x = edit.newCall ∧ xc = edit.original)) := by
  unfold CallEdit.source at atX
  split at atX
  · rename_i atBlock
    by_cases atCall : k = edit.index.val
    · subst atCall
      have oldAt := edit.oldAt
      rw [← atBlock, at_] at oldAt
      cases Option.some.inj oldAt
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp edit.originalAt).1] at atX
      cases Option.some.inj atX
      exact ⟨edit.original, edit.originalAt, .inr ⟨rfl, rfl⟩⟩
    · rw [List.getElem?_set_ne (Ne.symm atCall)] at atX
      exact ⟨x, atX, .inl rfl⟩
  · exact ⟨x, atX, .inl rfl⟩

/-- **An edited edge lifts to a caller walk between canonical positions.** -/
theorem CallEdit.lift_edge {u u' w' : Pos} (canon : edit.Canon u u') (edge : PosEdge edit.updated u' w') :
    ∃ w, edit.Canon w w' ∧ Relation.ReflTransGen
      (fun x y => PosEdge edit.caller x y ∧ (edit.Image y w' ∨ edit.DroppedPos y)) u w := by
  obtain ⟨blk', atU', step⟩ := edge
  obtain ⟨original', originalAt', _, term, lengthEq, pointwise⟩ := edit.row_shape atU'
  obtain ⟨rowEq, row0, at_, cases⟩ := canon
  obtain ⟨u1, u2⟩ := u
  obtain ⟨u1', u2'⟩ := u'
  simp only at rowEq at_ cases atU' originalAt' step
  subst rowEq
  have sameRow : original' = row0 := Option.some.inj (originalAt'.symm.trans at_)
  subst original'
  simp only at lengthEq pointwise
  have length := edit.source_length u1 row0
  obtain ⟨lengthAfter, _, _⟩ := edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have rowsLength : edit.updated.blocks.val.length = edit.caller.blocks.val.length := lengthAfter
  -- Moving into a target row and on to its canonical position.
  have enter : ∀ (z : Nat), z < edit.caller.blocks.val.length →
      PosEdge edit.caller (u1, u2) (z, 0) →
      ∃ w, edit.Canon w (z, 0) ∧ Relation.ReflTransGen
        (fun x y => PosEdge edit.caller x y ∧ (edit.Image y (z, 0) ∨ edit.DroppedPos y)) (u1, u2) w := by
    intro z zInside jump
    obtain ⟨target, targetAt⟩ : ∃ target, edit.caller.blocks.val[z]? = some target :=
      ⟨_, List.getElem?_eq_getElem zInside⟩
    obtain ⟨k, canon, path⟩ := edit.skip targetAt (j := 0) (Nat.zero_le _)
    refine ⟨(z, k), by simpa [keptBefore] using canon, Relation.ReflTransGen.head ⟨jump, .inl ⟨rfl, target, targetAt, by simp [keptBefore]⟩⟩ ?_⟩
    exact rtg_mono (fun _ _ ⟨e, d⟩ => ⟨e, .inr d⟩) path
  rcases step with ⟨below, rfl⟩ | ⟨x', e, atX', exitAt, rfl, eInside⟩ | ⟨atEnd, arm, zero, aInside⟩
  · -- the next instruction
    rcases cases with ⟨x, atX, kept, count⟩ | ⟨_, ends⟩
    · have uInside : u2 < row0.instrs.val.length := by rw [← length]; exact (List.getElem?_eq_some_iff.mp atX).1
      have next : keptBefore (KeptBy tuple) (edit.source u1 row0) (u2 + 1) = u2' + 1 := by
        rw [keptBefore_succ _ atX, count]
        simp [kept]
      obtain ⟨k, canon, path⟩ := edit.skip at_ (j := u2 + 1) (by omega)
      rw [next] at canon
      refine ⟨(u1, k), canon, Relation.ReflTransGen.head ⟨⟨row0, at_, .inl ⟨uInside, rfl⟩⟩,
        .inl ⟨rfl, row0, at_, next⟩⟩ ?_⟩
      exact rtg_mono (fun _ _ ⟨e, d⟩ => ⟨e, .inr d⟩) path
    · omega
  · -- a side exit
    rcases cases with ⟨x, atX, kept, count⟩ | ⟨_, ends⟩
    · have filteredAt := filter_at (KeptBy tuple) atX kept
      rw [count] at filteredAt
      obtain ⟨x'', at'', subst⟩ := pointwise _ x filteredAt
      rw [atX'] at at''
      cases Option.some.inj at''
      rw [(subst_shape subst).2] at exitAt
      obtain ⟨xc, xcAt, relation⟩ := edit.caller_instr at_ atX
      have exitC : sideExit xc = some e := by
        rcases relation with rfl | ⟨rfl, rfl⟩
        · exact exitAt
        · obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
          rw [shape]
          exact exitAt
      have eCaller : e.val < edit.caller.blocks.val.length := by rw [← rowsLength]; exact eInside
      exact enter e.val eCaller ⟨row0, at_, .inr (.inl ⟨xc, e, xcAt, exitC, rfl, eCaller⟩)⟩
    · have := (List.getElem?_eq_some_iff.mp atX').1
      omega
  · -- a terminator arm
    obtain ⟨w1, w2⟩ := w'
    simp only at zero arm aInside atEnd
    subst zero
    rcases cases with ⟨x, atX, kept, count⟩ | ⟨atEnd', _⟩
    · have := keptBefore_lt_length (KeptBy tuple) atX kept
      omega
    · rw [armTargets_subst term] at arm
      have aCaller : w1 < edit.caller.blocks.val.length := by rw [← rowsLength]; exact aInside
      exact enter w1 aCaller ⟨row0, at_, .inr (.inr ⟨atEnd', arm, rfl, aCaller⟩)⟩

theorem CallEdit.updated_rows_length : edit.updated.blocks.val.length = edit.caller.blocks.val.length :=
  (edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).1

/-- **Every edited path lifts to a caller path between canonical
positions**, keeping any condition that holds of a caller position whenever
it holds of its image, and holds after every dropped projection. -/
theorem CallEdit.lift_path {P P' : Pos → Prop} (image : ∀ p p', edit.Image p p' → P' p' → P p)
    (dropped : ∀ p, edit.DroppedPos p → P p) {u' : Pos} (rows : 0 < edit.updated.blocks.val.length)
    (path : Relation.ReflTransGen (fun x y => PosEdge edit.updated x y ∧ P' y) (0, 0) u') :
    ∃ u, edit.Canon u u' ∧ Relation.ReflTransGen (fun x y => PosEdge edit.caller x y ∧ P y) (0, 0) u := by
  induction path with
  | refl =>
    rw [edit.updated_rows_length] at rows
    obtain ⟨row0, at0⟩ : ∃ row0, edit.caller.blocks.val[0]? = some row0 := ⟨_, List.getElem?_eq_getElem rows⟩
    obtain ⟨k, canon, path⟩ := edit.skip at0 (j := 0) (Nat.zero_le _)
    exact ⟨(0, k), by simpa [keptBefore] using canon, rtg_mono (fun _ _ ⟨e, d⟩ => ⟨e, dropped _ d⟩) path⟩
  | tail _ step ih =>
    obtain ⟨u, canon, prior⟩ := ih
    obtain ⟨edge, holds⟩ := step
    obtain ⟨w, canonW, segment⟩ := edit.lift_edge canon edge
    refine ⟨w, canonW, prior.trans (rtg_mono (fun _ y ⟨e, which⟩ => ⟨e, ?_⟩) segment)⟩
    rcases which with img | d
    · exact image _ _ img holds
    · exact dropped _ d

/-- **Dominance by a caller site that is not right after a dropped
projection carries to its image.** -/
theorem CallEdit.pdom {s s' u u' : Pos} (site : ¬ edit.DroppedPos s) (img : edit.Image s s')
    (canon : edit.Canon u u') (dominates : PDom edit.caller s u) : PDom edit.updated s' u' := by
  rcases dominates with root | blocked
  · subst root
    obtain ⟨row, original, _, count⟩ := img
    left
    exact Prod.ext row.symm (by simpa [keptBefore] using count.symm)
  · right
    intro avoids
    obtain ⟨_, original, at_, _⟩ := id canon
    have rows : 0 < edit.updated.blocks.val.length := by
      rw [edit.updated_rows_length]
      have := (List.getElem?_eq_some_iff.mp at_).1
      omega
    obtain ⟨v, canonV, path⟩ := edit.lift_path (P := fun p => p ≠ s) (P' := fun p => p ≠ s')
      (fun p p' imgP different same => different (edit.image_unique (same ▸ imgP) img))
      (fun p d same => site (same ▸ d)) rows avoids
    obtain rfl := edit.canon_unique canon canonV
    exact blocked path

/-- Reachability carries back to the canonical position. -/
theorem CallEdit.preach {u u' : Pos} (canon : edit.Canon u u') (reached : PReach edit.updated u') :
    PReach edit.caller u := by
  obtain ⟨_, original, at_, _⟩ := id canon
  have rows : 0 < edit.updated.blocks.val.length := by
    rw [edit.updated_rows_length]
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  obtain ⟨v, canonV, path⟩ := edit.lift_path (P := fun _ => True) (P' := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) rows (rtg_mono (fun _ _ e => ⟨e, trivial⟩) reached)
  obtain rfl := edit.canon_unique canon canonV
  exact rtg_mono (fun _ _ e => e.1) path

end Edit

end BeamcProofs.Opt.Extracted.Sroa
