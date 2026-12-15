import BeamcProofs.SsaSym.SrcGrow

/-! # The src walk keeps the arena typed (rule 8: `ValSem.typed`, for `OkStep`)

`TypedOps f A`: every `Op` / `Fails` node's operands have the lanes `opSig` asks. The src side
interns trees (`Realized`); a tree is typed (`TreeTyped`) when its operations' operand lanes fit,
the lane of a symbol being `laneOf` in the arena it is read in. A realized typed tree keeps the arena
typed, and its root's lane is the tree's (`realized_typed`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.SsaSym.Ext

open BeamcCore.Opt
open BeamcProofs.SsaSym

/-- The operand-lane condition of `TypedOps` for one operation. -/
def OpFits (o : Nat) (la lb : Option ssa.ValType) (bNone : Prop) : Prop :=
  ∃ ins out, opSig o = some (ins, out) ∧
    match ins with
    | [x] => LaneFits x la ∧ bNone
    | [x, y] => LaneFits x la ∧ (bNone ∨ LaneFits y lb)
    | _ => False

theorem OpFits.congr {o : Nat} {la la' lb lb' : Option ssa.ValType} {P Q : Prop}
    (ha : la = la') (hb : lb = lb') (hpq : P ↔ Q) (h : OpFits o la lb P) : OpFits o la' lb' Q := by
  subst ha hb
  obtain ⟨ins, out, hs, hm⟩ := h
  refine ⟨ins, out, hs, ?_⟩
  match ins, hm with
  | [x], hm => exact ⟨hm.1, hpq.mp hm.2⟩
  | [x, y], hm => exact ⟨hm.1, hm.2.imp hpq.mp id⟩

theorem typedOps_iff {f : ssa.SsaFunction} {A : Arena} :
    TypedOps f A ↔ ∀ (j o a b : Nat), (A[j]? = some (Node.op o a b) ∨ A[j]? = some (Node.fails o a b)) →
      OpFits o (laneOf f A a) (laneOf f A b) (b = NONE) := Iff.rfl

theorem laneOf_get {f : ssa.SsaFunction} {A : Arena} {i : Nat} {n : Node} (h : A[i]? = some n) :
    laneOf f A i = laneOf f [n] 0 := by
  unfold laneOf; rw [h]; rfl

theorem laneOf_prefix {f : ssa.SsaFunction} {A A' : Arena} (pre : A <+: A') {i : Nat}
    (hi : i < A.length) : laneOf f A' i = laneOf f A i := by
  unfold laneOf; rw [getElem?_of_prefix pre hi]

theorem laneOf_none {f : ssa.SsaFunction} {A : Arena} (h : A.length ≤ NONE) : laneOf f A NONE = none := by
  unfold laneOf; rw [List.getElem?_eq_none h]

/-- `TypedOps` survives a growth whose new operations are typed. -/
theorem typedOps_grow {f : ssa.SsaFunction} {A A' : Arena} (ty : TypedOps f A) (wf : A.WF)
    (pre : A <+: A') (bd : A'.length ≤ NONE)
    (new : ∀ j o a b, A.length ≤ j → (A'[j]? = some (Node.op o a b) ∨ A'[j]? = some (Node.fails o a b)) →
      OpFits o (laneOf f A' a) (laneOf f A' b) (b = NONE)) : TypedOps f A' := by
  rw [typedOps_iff] at ty ⊢
  intro j o a b hj
  by_cases jl : j < A.length
  · have hj' : A[j]? = some (Node.op o a b) ∨ A[j]? = some (Node.fails o a b) := by
      rwa [getElem?_of_prefix pre jl] at hj
    obtain ⟨al, bl⟩ := wf j o a b hj'
    refine (ty j o a b hj').congr (laneOf_prefix pre (by omega)).symm ?_ Iff.rfl
    rcases bl with rfl | bl
    · by_cases hn : NONE < A.length
      · exact (laneOf_prefix pre hn).symm
      · rw [laneOf_none (A := A) (by omega), laneOf_none (A := A') bd]
    · exact (laneOf_prefix pre (by omega)).symm
  · exact new j o a b (by omega) hj

/-- The lane of a tree's root. -/
def laneT (f : ssa.SsaFunction) (A : Arena) : STree → Option ssa.ValType
  | .sym i => laneOf f A i
  | .absent => none
  | .leaf n => laneOf f [n] 0
  | .op o _ _ => (opSig o).map (·.2)
  | .fails .. => none

/-- Every operation of the tree has operands of the lanes its code asks. -/
def TreeTyped (f : ssa.SsaFunction) (A : Arena) : STree → Prop
  | .op o a b | .fails o a b =>
    TreeTyped f A a ∧ TreeTyped f A b ∧ OpFits o (laneT f A a) (laneT f A b) (b.isAbsent = true)
  | _ => True

theorem laneT_prefix {f : ssa.SsaFunction} {A A' : Arena} (pre : A <+: A') :
    ∀ {t : STree}, t.Ok A.length → laneT f A' t = laneT f A t
  | .sym _, h => laneOf_prefix pre h
  | .absent, _ => rfl
  | .leaf _, _ => rfl
  | .op .., _ => rfl
  | .fails .., _ => rfl

theorem treeTyped_prefix {f : ssa.SsaFunction} {A A' : Arena} (pre : A <+: A') :
    ∀ {t : STree}, t.Ok A.length → TreeTyped f A t → TreeTyped f A' t
  | .sym _, _, _ => trivial
  | .absent, _, _ => trivial
  | .leaf _, _, _ => trivial
  | .op _ a b, ⟨_, oa, ob⟩, ⟨ta, tb, fits⟩ =>
    ⟨treeTyped_prefix pre oa ta, treeTyped_prefix pre ob tb,
      fits.congr (laneT_prefix pre oa).symm (laneT_prefix pre ob).symm Iff.rfl⟩
  | .fails _ a b, ⟨_, oa, ob⟩, ⟨ta, tb, fits⟩ =>
    ⟨treeTyped_prefix pre oa ta, treeTyped_prefix pre ob tb,
      fits.congr (laneT_prefix pre oa).symm (laneT_prefix pre ob).symm Iff.rfl⟩

/-- An interned leaf keeps the arena typed. -/
theorem InternR.typed_leaf {f : ssa.SsaFunction} {A A' : Arena} {n : Node} {i : Nat}
    (r : InternR A n A' i) (leaf : IsLeafNode n) (ty : TypedOps f A) (wf : A.WF)
    (bd : A'.length ≤ NONE) : TypedOps f A' := by
  refine typedOps_grow ty wf r.pre bd fun j o a b hj e => ?_
  exfalso
  rcases r.shape with rfl | rfl
  · rcases e with e | e <;> simp [List.getElem?_eq_none hj] at e
  · rcases e with e | e <;>
    · rw [List.getElem?_append_right hj] at e
      rcases (by omega : j - A.length = 0 ∨ 0 < j - A.length) with h0 | h0
      · rw [h0] at e; simp at e; subst e; exact leaf
      · simp [List.getElem?_eq_none (by simp; omega : [n].length ≤ j - A.length)] at e

/-- An interned operation whose operands fit keeps the arena typed. -/
theorem InternR.typed_op {f : ssa.SsaFunction} {A A' : Arena} {n : Node} {i o a b : Nat}
    (r : InternR A n A' i) (hn : n = .op o a b ∨ n = .fails o a b)
    (fits : OpFits o (laneOf f A a) (laneOf f A b) (b = NONE))
    (al : a < A.length) (bl : b = NONE ∨ b < A.length)
    (ty : TypedOps f A) (wf : A.WF) (bd : A'.length ≤ NONE) : TypedOps f A' := by
  refine typedOps_grow ty wf r.pre bd fun j o' a' b' hj e => ?_
  rcases r.shape with rfl | rfl
  · rcases e with e | e <;> simp [List.getElem?_eq_none hj] at e
  · have e' : n = .op o' a' b' ∨ n = .fails o' a' b' := by
      rcases e with e | e <;>
      · rw [List.getElem?_append_right hj] at e
        rcases (by omega : j - A.length = 0 ∨ 0 < j - A.length) with h0 | h0
        · rw [h0] at e; simp at e
          first | exact .inl e | exact .inr e
        · simp [List.getElem?_eq_none (by simp; omega : [n].length ≤ j - A.length)] at e
    have same : o' = o ∧ a' = a ∧ b' = b := by
      rcases hn with rfl | rfl <;> rcases e' with e' | e' <;> simp_all
    obtain ⟨rfl, rfl, rfl⟩ := same
    refine fits.congr (laneOf_prefix (List.prefix_append _ _) al).symm ?_ Iff.rfl
    rcases bl with rfl | bl
    · by_cases hN : NONE < A.length
      · exact (laneOf_prefix (List.prefix_append _ _) hN).symm
      · have : A.length ≤ NONE := Nat.le_trans r.pre.length_le bd
        rw [laneOf_none (A := A) this, laneOf_none bd]
    · exact (laneOf_prefix (List.prefix_append _ _) bl).symm

/-- **A realized typed tree keeps the arena typed**, and its root has the tree's lane. -/
theorem realized_typed {f : ssa.SsaFunction} {A A' : Arena} {t : STree} {i : Nat}
    (h : Realized A t A' i) :
    A.WF → t.Ok A.length → TreeTyped f A t → TypedOps f A → A'.length < NONE →
      TypedOps f A' ∧ laneOf f A' i = laneT f A t := by
  induction h with
  | sym => intro _ _ _ ty _; exact ⟨ty, rfl⟩
  | absent => intro _ _ _ ty bd; exact ⟨ty, laneOf_none (by omega)⟩
  | leaf r =>
    intro wf ok _ ty _
    exact ⟨r.typed_leaf ok ty wf (by omega), laneOf_get r.get⟩
  | @op A0 a b o A1 ia A2 ib A3 i3 ra rb r iha ihb =>
    intro wf ⟨a0, oka, okb⟩ ⟨ta, tb, fits⟩ ty bd
    have pa := realized_prefix ra
    have pb := realized_prefix rb
    have l2 := r.pre.length_le
    have l1 := pb.length_le
    obtain ⟨-, wf1, -, ia1⟩ := realized_basic ra wf oka
    obtain ⟨-, wf2, ibn, ib2⟩ := realized_basic rb wf1 (okb.mono pa.length_le)
    obtain ⟨ty1, la⟩ := iha wf oka ta ty (by omega)
    obtain ⟨ty2, lb⟩ := ihb wf1 (okb.mono pa.length_le) (treeTyped_prefix pa okb tb) ty1 (by omega)
    have ial := ia1 a0
    refine ⟨r.typed_op (.inl rfl) ?_ (by omega) ?_ ty2 wf2 (by omega), by rw [laneOf_get r.get]; rfl⟩
    · refine fits.congr ?_ ?_ ?_
      · rw [laneOf_prefix pb ial, la]
      · rw [lb, laneT_prefix pa okb]
      · constructor
        · intro hb; exact ibn hb
        · intro hb; cases hab : b.isAbsent
          · have := ib2 hab; omega
          · rfl
    · cases hab : b.isAbsent
      · exact .inr (ib2 hab)
      · exact .inl (ibn hab)
  | @fails A0 a b o A1 ia A2 ib A3 i3 ra rb r iha ihb =>
    intro wf ⟨a0, oka, okb⟩ ⟨ta, tb, fits⟩ ty bd
    have pa := realized_prefix ra
    have pb := realized_prefix rb
    have l2 := r.pre.length_le
    have l1 := pb.length_le
    obtain ⟨-, wf1, -, ia1⟩ := realized_basic ra wf oka
    obtain ⟨-, wf2, ibn, ib2⟩ := realized_basic rb wf1 (okb.mono pa.length_le)
    obtain ⟨ty1, la⟩ := iha wf oka ta ty (by omega)
    obtain ⟨ty2, lb⟩ := ihb wf1 (okb.mono pa.length_le) (treeTyped_prefix pa okb tb) ty1 (by omega)
    have ial := ia1 a0
    refine ⟨r.typed_op (.inr rfl) ?_ (by omega) ?_ ty2 wf2 (by omega), ?_⟩
    · refine fits.congr ?_ ?_ ?_
      · rw [laneOf_prefix pb ial, la]
      · rw [lb, laneT_prefix pa okb]
      · constructor
        · intro hb; exact ibn hb
        · intro hb; cases hab : b.isAbsent
          · have := ib2 hab; omega
          · rfl
    · cases hab : b.isAbsent
      · exact .inr (ib2 hab)
      · exact .inl (ibn hab)
    · rw [laneOf_get r.get]; rfl
  | @opSwap A0 a b o A1 ib A2 ia A3 i3 rb ra r ihb iha =>
    intro wf ⟨a0, oka, okb⟩ ⟨ta, tb, fits⟩ ty bd
    have pb := realized_prefix rb
    have pa := realized_prefix ra
    have l2 := r.pre.length_le
    have l1 := pa.length_le
    obtain ⟨-, wf1, ibn, ib1⟩ := realized_basic rb wf okb
    obtain ⟨-, wf2, -, ia2⟩ := realized_basic ra wf1 (oka.mono pb.length_le)
    obtain ⟨ty1, lb⟩ := ihb wf okb tb ty (by omega)
    obtain ⟨ty2, la⟩ := iha wf1 (oka.mono pb.length_le) (treeTyped_prefix pb oka ta) ty1 (by omega)
    have ial := ia2 a0
    refine ⟨r.typed_op (.inl rfl) ?_ ial ?_ ty2 wf2 (by omega), by rw [laneOf_get r.get]; rfl⟩
    · refine fits.congr ?_ ?_ ?_
      · rw [la, laneT_prefix pb oka]
      · cases hab : b.isAbsent
        · rw [laneOf_prefix pa (ib1 hab), lb]
        · rw [ibn hab]
          have : laneT f A0 b = none := by cases b <;> simp_all [STree.isAbsent, laneT]
          rw [this]
          by_cases hN : NONE < A2.length
          · omega
          · exact (laneOf_none (A := A2) (by omega)).symm
      · constructor
        · intro hb; exact ibn hb
        · intro hb; cases hab : b.isAbsent
          · have := ib1 hab; omega
          · rfl
    · cases hab : b.isAbsent
      · exact .inr (Nat.lt_of_lt_of_le (ib1 hab) l1)
      · exact .inl (ibn hab)

/-! ## The recipes are typed -/

/-- The operand symbols have the lanes of the operands' declared types. -/
def ArgLanes (f : ssa.SsaFunction) (A : Arena) (ops : List ssa.ValId) (args : List Nat) : Prop :=
  ∀ j v, ops[j]? = some v → (laneOf f A (arg args j)).map valTypeCode = (valType f v).map valTypeCode

/-- The tree's root has the lane of `d`'s declared type. -/
def LaneIs (f : ssa.SsaFunction) (A : Arena) (t : STree) (d : ssa.ValId) : Prop :=
  (laneT f A t).map valTypeCode = (valType f d).map valTypeCode

/-- The destinations `instr_sym` does not check (pending V1b's fail-closed checks: `ConstNil`,
`ConstLiteral`, `MakeCons` with a `Term` destination). -/
def DstChecked (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .ConstNil d | .ConstLiteral d _ | .MakeCons d _ _ => hasType f d .Term = true
  | _ => True

theorem hasType_code {f : ssa.SsaFunction} {v : ssa.ValId} {t : ssa.ValType} (h : hasType f v t = true) :
    (valType f v).map valTypeCode = some (valTypeCode t) := by
  unfold hasType at h; simpa using h

theorem listTree_typed {f : ssa.SsaFunction} {A : Arena} :
    ∀ {xs : List Nat}, (∀ x ∈ xs, (laneOf f A x).map valTypeCode = some (valTypeCode .Term)) →
      TreeTyped f A (listTree xs) ∧ (xs ≠ [] → laneT f A (listTree xs) = some .Term)
  | [], _ => ⟨trivial, fun h => absurd rfl h⟩
  | x :: xs, h => by
    obtain ⟨ty, ln⟩ := listTree_typed (xs := xs) (fun y hy => h y (by simp [hy]))
    refine ⟨⟨trivial, ty, ⟨[some .Term, some .Term], .Term, rfl, ?_⟩⟩, fun _ => rfl⟩
    refine ⟨by simpa [LaneFits, laneT] using h x (by simp), ?_⟩
    cases xs with
    | nil => exact .inl rfl
    | cons y ys =>
      right
      simp [LaneFits, ln (by simp), valTypeCode]

theorem recipe_typed {f : ssa.SsaFunction} {A : Arena} {ins : ssa.SsaInstr} {args : List Nat}
    (lanes : ArgLanes f A (symOperands ins) args) (chk : DstChecked f ins)
    (hlen : (symOperands ins).length = args.length) :
    (∀ d t, recipe f ins args = .pure d t → TreeTyped f A t ∧ LaneIs f A t d) ∧
    (∀ d t u e, recipe f ins args = .fallible d t u e →
      TreeTyped f A t ∧ TreeTyped f A u ∧ LaneIs f A t d) := by
  have L0 := lanes 0
  have L1 := lanes 1
  cases ins <;>
    simp only [symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, DstChecked] at L0 L1 hlen chk <;>
    refine ⟨fun d t h => ?_, fun d t u e h => ?_⟩ <;>
    simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp only [Recipe.pure.injEq, Recipe.fallible.injEq, reduceCtorEq] at h <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> (try obtain ⟨rfl, rfl, rfl, rfl⟩ := h)
  all_goals first
    | (simp_all [TreeTyped, OpFits, opSig, LaneFits, laneT, LaneIs, laneOf, valTypeCode, boxT,
        hasType, STree.isAbsent]; done)
    | (trace_state; sorry)

end BeamcProofs.SsaSym.Ext
