import BeamcProofs.SsaSym.SrcGrow
import BeamcProofs.Ssa.VerifyWF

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

@[simp] theorem laneOf_single (f : ssa.SsaFunction) (n : Node) : laneOf f [n] 0 =
    match n with
    | .val v => f.val_types.val[v]?
    | .int _ | .atomC _ | .nilC | .floatC _ | .litC _ => some .Term
    | .i64C _ => some .I64
    | .boolC _ => some .Bool
    | .f64C _ => some .F64
    | .op o _ _ => (opSig o).map (·.2)
    | _ => none := by
  unfold laneOf; cases n <;> rfl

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

theorem opSig_tt {c : Nat} (h : c < 100) : opSig (100 + c) = some ([some .Term], .Bool) := by
  have h1 : 100 ≤ 100 + c ∧ 100 + c < 200 := ⟨by omega, by omega⟩
  unfold opSig; rw [if_pos h1]

theorem opSig_cmp {c : Nat} (h : c < 100) : opSig (200 + c) = some ([some .Term, some .Term], .Bool) := by
  have h1 : ¬ (100 ≤ 200 + c ∧ 200 + c < 200) := by omega
  have h2 : 200 ≤ 200 + c ∧ 200 + c < 300 := ⟨by omega, by omega⟩
  unfold opSig; rw [if_neg h1, if_pos h2]

theorem typeTestCode_lt (t : ssa.TypeTest) : typeTestCode t < 100 := by cases t <;> decide

theorem cmpCode_lt (c : ssa.CmpOp) : cmpCode c < 100 := by cases c <;> decide

theorem opSig_tt' (t : ssa.TypeTest) : opSig (100 + typeTestCode t) = some ([some .Term], .Bool) :=
  opSig_tt (typeTestCode_lt t)

theorem opSig_cmp' (c : ssa.CmpOp) :
    opSig (200 + cmpCode c) = some ([some .Term, some .Term], .Bool) :=
  opSig_cmp (cmpCode_lt c)

theorem makeTuple_typed {f : ssa.SsaFunction} {A : Arena} {ops : List ssa.ValId} {args : List Nat}
    (lanes : ArgLanes f A ops args) (hlen : ops.length = args.length)
    (hall : ∀ v ∈ ops, hasType f v .Term = true) (n : Int) (d : ssa.ValId)
    (hd : hasType f d .Term = true) :
    TreeTyped f A (.op 14 (.leaf (.int n)) (listTree args)) ∧
      LaneIs f A (.op 14 (.leaf (.int n)) (listTree args)) d := by
  have hx : ∀ x ∈ args, (laneOf f A x).map valTypeCode = some (valTypeCode .Term) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hv : ops[j]? = some ops[j] := List.getElem?_eq_getElem (by omega)
    have e := lanes j _ hv
    have ha : arg args j = args[j] := by simp [arg, List.getElem?_eq_getElem hj]
    rw [ha] at e
    rw [e]
    exact hasType_code (hall _ (List.getElem_mem _))
  obtain ⟨ty, -⟩ := listTree_typed hx
  refine ⟨⟨trivial, ty, ⟨[some .Term, some .Term], .Term, rfl, ?_⟩⟩, ?_⟩
  · refine ⟨by simp [LaneFits, laneT, valTypeCode], ?_⟩
    cases hxs : args with
    | nil => exact .inl rfl
    | cons y ys =>
      right
      have := (listTree_typed hx).2 (by simp [hxs])
      rw [hxs] at this
      simp [LaneFits, this, valTypeCode]
  · simp [LaneIs, laneT, opSig, hasType_code hd, valTypeCode]

theorem boxT_typed {f : ssa.SsaFunction} {A : Arena} {t : STree} {d : ssa.ValId}
    (ht : TreeTyped f A t) (hl : laneT f A t = some .Bool)
    (hd : (valType f d).map valTypeCode = some (valTypeCode .Bool) ∨
      (valType f d).map valTypeCode = some (valTypeCode .Term)) :
    TreeTyped f A (boxT ((valType f d).map valTypeCode == some (valTypeCode .Term)) t) ∧
      LaneIs f A (boxT ((valType f d).map valTypeCode == some (valTypeCode .Term)) t) d := by
  rcases hd with hd | hd
  · rw [hd]
    simp only [boxT, valTypeCode]
    exact ⟨ht, by simp [LaneIs, hl, hd, valTypeCode]⟩
  · rw [hd]
    simp only [boxT, beq_self_eq_true, ite_true]
    refine ⟨⟨ht, trivial, [some .Bool], .Term, rfl, by simp [LaneFits, hl, valTypeCode], rfl⟩, ?_⟩
    simp [LaneIs, laneT, opSig, hd, valTypeCode]

theorem lane_term {f : ssa.SsaFunction} {A : Arena} {ops : List ssa.ValId} {args : List Nat}
    (lanes : ArgLanes f A ops args)
    (hall : (ops.all fun x => (valType f x).map valTypeCode == some (valTypeCode .Term)) = true)
    {j : Nat} (hj : j < ops.length) : LaneFits (some .Term) (laneT f A (.sym (arg args j))) := by
  have hv : ops[j]? = some ops[j] := List.getElem?_eq_getElem hj
  simp only [LaneFits, laneT]
  rw [lanes j _ hv]
  have := List.all_eq_true.mp hall _ (List.getElem_mem hj)
  simpa using this

theorem lf_term {f : ssa.SsaFunction} {A : Arena} {args : List Nat} {P : List ssa.ValId} {j : Nat}
    {p : ssa.ValId} (L : ∀ v, P[j]? = some v → (laneOf f A (arg args j)).map valTypeCode =
      (valType f v).map valTypeCode) (hp : P[j]? = some p)
    (hall : (P.all fun x => (valType f x).map valTypeCode == some (valTypeCode .Term)) = true) :
    LaneFits (some .Term) (laneT f A (.sym (arg args j))) := by
  simp only [LaneFits, laneT]
  rw [L p hp]
  have := List.all_eq_true.mp hall p (List.mem_of_getElem? hp)
  simpa using this

theorem tt_typed {f : ssa.SsaFunction} {A : Arena} {args : List Nat} {P : List ssa.ValId}
    {p d : ssa.ValId} {t : ssa.TypeTest}
    (L0 : ∀ v, P[0]? = some v → (laneOf f A (arg args 0)).map valTypeCode =
      (valType f v).map valTypeCode) (hP : P = [p])
    (hd : (valType f d).map valTypeCode = some (valTypeCode .Bool) ∨
      (valType f d).map valTypeCode = some (valTypeCode .Term))
    (hall : (P.all fun x => (valType f x).map valTypeCode == some (valTypeCode .Term)) = true) :
    TreeTyped f A (boxT ((valType f d).map valTypeCode == some (valTypeCode .Term))
        (.op (100 + typeTestCode t) (.sym (arg args 0)) .absent)) ∧
      LaneIs f A (boxT ((valType f d).map valTypeCode == some (valTypeCode .Term))
        (.op (100 + typeTestCode t) (.sym (arg args 0)) .absent)) d := by
  refine boxT_typed ?_ (by simp [laneT, opSig_tt']) hd
  simp only [TreeTyped]
  exact ⟨trivial, trivial, [some .Term], .Bool, opSig_tt' t,
    lf_term (p := p) L0 (by simp [hP]) hall, rfl⟩

theorem cmp_typed {f : ssa.SsaFunction} {A : Arena} {args : List Nat} {P : List ssa.ValId}
    {p q d : ssa.ValId} {c : ssa.CmpOp}
    (L0 : ∀ v, P[0]? = some v → (laneOf f A (arg args 0)).map valTypeCode =
      (valType f v).map valTypeCode)
    (L1 : ∀ v, P[1]? = some v → (laneOf f A (arg args 1)).map valTypeCode =
      (valType f v).map valTypeCode) (hP : P = [p, q])
    (hd : (valType f d).map valTypeCode = some (valTypeCode .Bool) ∨
      (valType f d).map valTypeCode = some (valTypeCode .Term))
    (hall : (P.all fun x => (valType f x).map valTypeCode == some (valTypeCode .Term)) = true) :
    TreeTyped f A (boxT ((valType f d).map valTypeCode == some (valTypeCode .Term))
        (.op (200 + cmpCode c) (.sym (arg args 0)) (.sym (arg args 1)))) ∧
      LaneIs f A (boxT ((valType f d).map valTypeCode == some (valTypeCode .Term))
        (.op (200 + cmpCode c) (.sym (arg args 0)) (.sym (arg args 1)))) d := by
  refine boxT_typed ?_ (by simp [laneT, opSig_cmp']) hd
  simp only [TreeTyped]
  exact ⟨trivial, trivial, [some .Term, some .Term], .Bool, opSig_cmp' c,
    lf_term (p := p) L0 (by simp [hP]) hall, .inr (lf_term (p := q) L1 (by simp [hP]) hall)⟩

set_option maxHeartbeats 3000000 in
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
  all_goals (try simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
    Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at L0 L1)
  all_goals (try simp only [Bool.and_eq_true, Bool.or_eq_true] at *)
  all_goals (try simp only [hasType, beq_iff_eq] at *)
  all_goals first
    | (simp_all [TreeTyped, OpFits, opSig, LaneFits, laneT, LaneIs, valTypeCode, boxT,
        STree.isAbsent, laneOf_single, OP_ADD_I64, OP_ADD_I64_WRAP, OP_ADD_TERM, OP_BOX_BOOL,
        OP_CONS_HEAD, OP_CONS_TAIL, OP_EQ_I64, OP_LT_I64, OP_MUL_I64, OP_MUL_I64_WRAP, OP_MUL_TERM,
        OP_SUB_I64, OP_SUB_I64_WRAP, OP_SUB_TERM, OP_TUPLE_GET]; done)
    | (refine makeTuple_typed lanes hlen ?_ _ _ ?_ <;> simp_all [List.all_eq_true, hasType, symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands]; done)
    | (obtain ⟨hd, hall⟩ := ‹(_ ∨ _) ∧ _›
       refine boxT_typed ?_ ?_ hd <;>
        simp_all [TreeTyped, OpFits, laneT, STree.isAbsent, opSig_tt',
          opSig_cmp', opSig, LaneFits, valTypeCode, List.all_eq_true]; done)
    | (refine boxT_typed ?_ ?_ ?_ <;>
        simp_all [TreeTyped, OpFits, laneT, STree.isAbsent, opSig_tt',
          opSig_cmp', opSig, LaneFits, valTypeCode]; done)
    | (obtain ⟨hd, hall⟩ := ‹(_ ∨ _) ∧ _›; exact tt_typed L0 ‹_› hd hall)
    | (obtain ⟨hd, hall⟩ := ‹(_ ∨ _) ∧ _›; exact cmp_typed L0 L1 ‹_› hd hall)

/-- The realized root has the tree's lane. -/
theorem realized_lane {f : ssa.SsaFunction} {A A' : Arena} {t : STree} {i : Nat}
    (h : Realized A t A' i) (bd : A'.length ≤ NONE) : laneOf f A' i = laneT f A t := by
  cases h with
  | sym => rfl
  | absent => exact laneOf_none bd
  | leaf r => exact laneOf_get r.get
  | op _ _ r => rw [laneOf_get r.get]; rfl
  | fails _ _ r => rw [laneOf_get r.get]; rfl
  | opSwap _ _ r => rw [laneOf_get r.get]; rfl

/-- A constant row's leaf has its destination's lane. -/
theorem const_lane {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {u : ssa.ValId} {n : Node}
    (h : baseRecipe f ins [] = .pure u (.leaf n)) (chk : DstChecked f ins) :
    (laneOf f [n] 0).map valTypeCode = (valType f u).map valTypeCode := by
  cases ins <;> simp only [baseRecipe, boxT] at h <;> (repeat' split at h)
  all_goals first
    | (simp only [Recipe.pure.injEq, STree.leaf.injEq] at h; obtain ⟨rfl, rfl⟩ := h)
    | (exfalso; simp_all; done)
  all_goals simp only [DstChecked] at chk
  all_goals simp only [laneOf_single, Option.map_some]
  all_goals first
    | exact (hasType_code (t := .Term) ‹_›).symm
    | exact (hasType_code (t := .I64) ‹_›).symm
    | exact (hasType_code (t := .F64) ‹_›).symm
    | exact (hasType_code ((Bool.and_eq_true _ _).mp ‹_›).1).symm

/-- `recipe`'s destination checks hold (V1b's fail-closed checks on the destinations of
`ConstNil` / `ConstLiteral` / `MakeCons`, #1664). -/
def DstSafe (f : ssa.SsaFunction) : Prop :=
  ∀ ins (args : List Nat) d t, (recipe f ins args = .pure d t ∨ ∃ u e, recipe f ins args = .fallible d t u e) →
    DstChecked f ins

/-- `instr_sym` checks every destination lane (V1b #1664: `ConstNil`, `ConstLiteral`, `MakeCons`). -/
theorem dstSafe (f : ssa.SsaFunction) : DstSafe f := by
  intro ins args d t h
  cases ins <;> simp only [DstChecked] <;>
    rcases h with h | ⟨u, e, h⟩ <;> simp only [recipe, extRecipe, baseRecipe] at h <;>
    (repeat' split at h) <;> simp_all

theorem realized_lt_or_none {A A' : Arena} {t : STree} {i : Nat} (h : Realized A t A' i)
    (ok : t.Ok A.length) : i < A'.length ∨ i = NONE := by
  cases h with
  | sym => exact .inl ok
  | absent => exact .inr rfl
  | leaf r => exact .inl (List.getElem?_eq_some_iff.mp r.get).1
  | op _ _ r => exact .inl (List.getElem?_eq_some_iff.mp r.get).1
  | fails _ _ r => exact .inl (List.getElem?_eq_some_iff.mp r.get).1
  | opSwap _ _ r => exact .inl (List.getElem?_eq_some_iff.mp r.get).1

theorem take_get {ops : List Nat} {start n q : Nat} (hq : q < (take ops start n).length) :
    (take ops start n)[q] = arg ops (start + q) := by
  simp [take]

/-- An edge's operands have the lanes of the target's parameters (`TermOK`: each argument has its
parameter's type). -/
theorem edge_one_lanes {f : ssa.SsaFunction} {A : Arena} {syms : List Nat} {ops : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {tblk : ssa.SsaBlock} {start : Nat}
    (lanes : ∀ j v, ops[j]? = some v → (laneOf f A (arg syms j)).map valTypeCode = (valType f v).map valTypeCode)
    (hops : ∀ q (hq : q < args.length), ops[start + q]? = some args[q])
    (eok : BeamcProofs.Ssa.EdgeOK f target args) (ht : f.blocks.val[target.val]? = some tblk) :
    ∀ q (hq : q < (take syms start args.length).length) p, tblk.params.val[q]? = some p →
      (laneOf f A (take syms start args.length)[q]).map valTypeCode = (valType f p).map valTypeCode := by
  intro q hq p hp
  obtain ⟨htl, hlen, tys⟩ := eok
  have eb : f.blocks.val[target.val] = tblk := by
    rw [List.getElem?_eq_getElem htl] at ht; exact Option.some.inj ht
  have hqa : q < args.length := by simpa [take] using hq
  have hqp : q < tblk.params.val.length := (List.getElem?_eq_some_iff.mp hp).1
  have ep : tblk.params.val[q] = p := (List.getElem?_eq_some_iff.mp hp).2
  rw [take_get, lanes (start + q) _ (hops q hqa)]
  obtain ⟨ha, hpp, e⟩ := tys q hqa (by rw [eb]; exact hqp)
  simp only [valType, List.getElem?_eq_getElem ha, ← ep]
  subst eb
  simp only [List.getElem?_eq_getElem hpp, e]

/-- **The lanes of a taken edge**: each operand symbol of the edge has the lane of the target
parameter it binds. -/
theorem goto_edge_lanes {f : ssa.SsaFunction} {A : Arena} {t : ssa.SsaTerm} {syms : List Nat}
    {cond : Nat} {L : List (ssa.BlockId × List Nat)} {arm : Nat} {tb : ssa.BlockId} {xs : List Nat}
    {tblk : ssa.SsaBlock}
    (teq : termSym t syms = .goto cond L) (hL : L[arm]? = some (tb, xs))
    (lanes : ArgLanes f A (termOperands t) syms)
    (tok : BeamcProofs.Ssa.TermOK f t) (ht : f.blocks.val[tb.val]? = some tblk) :
    ∀ q (hq : q < xs.length) p, tblk.params.val[q]? = some p →
      (laneOf f A xs[q]).map valTypeCode = (valType f p).map valTypeCode := by
  cases t <;> simp only [termSym, reduceCtorEq] at teq
  case Jump target args =>
    simp only [TermSym.goto.injEq] at teq
    obtain ⟨-, rfl⟩ := teq
    rcases arm with _ | arm
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      exact edge_one_lanes (ops := args.val) (start := 0) lanes
        (fun q hq => by simp [List.getElem?_eq_getElem hq]) tok ht
    · simp at hL
  case Branch c t1 a1 t2 a2 =>
    simp only [TermSym.goto.injEq] at teq
    obtain ⟨-, rfl⟩ := teq
    simp only [BeamcProofs.Ssa.TermOK] at tok
    obtain ⟨-, ok1, ok2⟩ := tok
    rcases arm with _ | _ | arm
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      exact edge_one_lanes (ops := c :: a1.val ++ a2.val) (start := 1) lanes
        (fun q hq => by
          rw [show 1 + q = q + 1 by omega, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_left hq, List.getElem?_eq_getElem hq]) ok1 ht
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      exact edge_one_lanes (ops := c :: a1.val ++ a2.val) (start := 1 + a1.val.length) lanes
        (fun q hq => by
          rw [show 1 + a1.val.length + q = (a1.val.length + q) + 1 by omega, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_right (by omega), show a1.val.length + q - a1.val.length = q by omega,
            List.getElem?_eq_getElem hq]) ok2 ht
    · simp at hL

theorem listTree_leavesSrc : ∀ (xs : List Nat), (listTree xs).LeavesSrc
  | [] => trivial
  | _ :: xs => ⟨trivial, listTree_leavesSrc xs⟩

theorem boxT_leavesSrc {bx : Bool} {t : STree} (h : t.LeavesSrc) : (boxT bx t).LeavesSrc := by
  cases bx <;> simp [boxT, STree.LeavesSrc, h]

/-- The recipes' leaves are value constants. -/
theorem recipe_leavesSrc {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} :
    (∀ d t, recipe f ins args = .pure d t → t.LeavesSrc) ∧
    (∀ d t u e, recipe f ins args = .fallible d t u e → t.LeavesSrc ∧ u.LeavesSrc) := by
  cases ins <;> refine ⟨fun d t h => ?_, fun d t u e h => ?_⟩ <;>
    simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp only [Recipe.pure.injEq, Recipe.fallible.injEq, reduceCtorEq] at h <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> (try obtain ⟨rfl, rfl, rfl, rfl⟩ := h) <;>
    first
    | (simp [STree.LeavesSrc, SrcNode]; done)
    | exact boxT_leavesSrc (by simp [STree.LeavesSrc, SrcNode])
    | exact ⟨by simp [STree.LeavesSrc, SrcNode], listTree_leavesSrc _⟩
    | (simp_all [STree.LeavesSrc, SrcNode, listTree_leavesSrc]; done)

end BeamcProofs.SsaSym.Ext
