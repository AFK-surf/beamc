/-
`beamc_core::opt::facts`: lattice laws, soundness of `leq` / `join` / `meet` against a value
concretization, and soundness of the interval arithmetic used to discharge overflow checks,
proved directly on the Aeneas extraction in `BeamcCore/Opt/Funs.lean`.
-/
import BeamcCore.Opt.Funs

open Aeneas Aeneas.Std Result

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsProofs
open BeamcCore.Opt
abbrev VF := witness.ValFact

theorem atom_true_val : abi.ATOM_TRUE = 1#u32 := by unfold abi.ATOM_TRUE; rfl
theorem atom_false_val : abi.ATOM_FALSE = 0#u32 := by unfold abi.ATOM_FALSE; rfl

theorem is_bool_atom_eq (id : Std.U32) : opt.facts.is_bool_atom id = ok (decide (id.val = 0 ∨ id.val = 1)) := by
  unfold opt.facts.is_bool_atom
  rw [atom_true_val, atom_false_val]
  by_cases h1 : id = 1#u32
  · subst h1; simp
  · have : id.val ≠ 1 := fun h => h1 (by scalar_tac)
    simp [h1, this]
    constructor
    · intro h; subst h; simp
    · intro h; scalar_tac

@[simp] theorem ite_ok_eq {α} (c : Prop) [Decidable c] (x y z : α) :
    ((if c then ok x else ok y : Result α) = ok z) ↔ (if c then x = z else y = z) := by
  split <;> simp

/-! ## A value model -/

/-- Runtime values as far as the fact lattice can distinguish them. -/
inductive V where
  | int (z : Int)
  | atom (a : Nat)
  | nil
  | tuple (n : Nat)
  | float
  | other

/-- Concretization `γ` of a fact (`ATOM_FALSE = 0`, `ATOM_TRUE = 1`). -/
def gamma : witness.ValFact → V → Prop
  | .Any, _ => True
  | .SmallInt lo hi, .int z => lo.val ≤ z ∧ z ≤ hi.val
  | .Atom id, .atom a => a = id.val
  | .Boolean, .atom a => a = 0 ∨ a = 1
  | .Nil, .nil => True
  | .Tuple n, .tuple m => m = n.val
  | .Float, .float => True
  | _, _ => False

/-! ## `leq` is a partial order with top `Any` -/

/-- Pure closed form of the extracted `leq`. -/
def leqP : VF → VF → Bool
  | _, .Any => true
  | .SmallInt l1 h1, .SmallInt l2 h2 => decide (l2.val ≤ l1.val ∧ h1.val ≤ h2.val)
  | .Atom x, .Atom y => decide (x = y)
  | .Atom x, .Boolean => decide (x.val = 0 ∨ x.val = 1)
  | .Boolean, .Boolean => true
  | .Nil, .Nil => true
  | .Float, .Float => true
  | .Tuple x, .Tuple y => decide (x = y)
  | _, _ => false

theorem leq_smallint_iff (l1 h1 l2 h2 : Std.I64) :
    opt.facts.leq (.SmallInt l1 h1) (.SmallInt l2 h2) = ok (decide (l2.val ≤ l1.val ∧ h1.val ≤ h2.val)) := by
  simp only [opt.facts.leq]
  by_cases h : l2 ≤ l1
  · have : l2.val ≤ l1.val := by scalar_tac
    simp [h, this]
  · have : ¬ l2.val ≤ l1.val := by scalar_tac
    simp [h, this]

theorem leq_eq (a b : VF) : opt.facts.leq a b = ok (leqP a b) := by
  cases b with
  | Any => cases a <;> rfl
  | SmallInt l2 h2 =>
    cases a with
    | SmallInt l1 h1 => exact leq_smallint_iff l1 h1 l2 h2
    | _ => rfl
  | Atom y => cases a <;> rfl
  | Boolean => cases a <;> simp only [opt.facts.leq, leqP, is_bool_atom_eq] <;> rfl
  | Tuple y => cases a <;> rfl
  | _ => cases a <;> rfl

/-- The accepted pairs of `leq`. -/
theorem leqP_true (a b : VF) : leqP a b = true ↔
    b = .Any ∨
    (∃ l1 h1 l2 h2, a = .SmallInt l1 h1 ∧ b = .SmallInt l2 h2 ∧ l2.val ≤ l1.val ∧ h1.val ≤ h2.val) ∨
    (∃ x, a = .Atom x ∧ b = .Atom x) ∨
    (∃ x, a = .Atom x ∧ b = .Boolean ∧ (x.val = 0 ∨ x.val = 1)) ∨
    (a = .Boolean ∧ b = .Boolean) ∨ (a = .Nil ∧ b = .Nil) ∨ (a = .Float ∧ b = .Float) ∨
    (∃ x, a = .Tuple x ∧ b = .Tuple x) := by
  constructor
  · intro h
    cases b with
    | Any => exact Or.inl rfl
    | _ => cases a <;> simp only [leqP, Bool.false_eq_true, decide_eq_true_eq] at h <;> simp [h]
  · rintro (rfl | ⟨l1, h1, l2, h2, rfl, rfl, e1, e2⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl, hx⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;> simp [leqP, *]

theorem leq_ok (a b : VF) : ∃ r, opt.facts.leq a b = ok r := ⟨_, leq_eq a b⟩

theorem leq_any (a : VF) : opt.facts.leq a .Any = ok true := by
  rw [leq_eq]; cases a <;> rfl

theorem leq_refl (a : VF) : opt.facts.leq a a = ok true := by
  rw [leq_eq]; cases a <;> simp [leqP]

theorem leq_trans (a b c : VF) (hab : opt.facts.leq a b = ok true) (hbc : opt.facts.leq b c = ok true) :
    opt.facts.leq a c = ok true := by
  rw [leq_eq] at *; simp only [ok.injEq] at *
  rw [leqP_true] at hab hbc
  rcases hbc with rfl | ⟨l2, h2, l3, h3, rfl, rfl, e1, e2⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl, hx⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · cases a <;> rfl
  all_goals
    rcases hab with h | ⟨l1, h1, l2', h2', rfl, he, e3, e4⟩ | ⟨y, rfl, he⟩ | ⟨y, rfl, he, hy⟩ |
        ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨y, rfl, he⟩ <;>
      simp_all [leqP] <;> omega

/-- `leq` is sound: `a ⊑ b` implies `γ a ⊆ γ b`. -/
theorem leq_sound (a b : VF) (h : opt.facts.leq a b = ok true) (v : V) (hv : gamma a v) : gamma b v := by
  rw [leq_eq] at h; simp only [ok.injEq, leqP_true] at h
  rcases h with rfl | ⟨l1, h1, l2, h2, rfl, rfl, e1, e2⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl, hx⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;>
    cases v <;> simp_all [gamma] <;> omega

theorem leq_antisymm (a b : VF) (hab : opt.facts.leq a b = ok true) (hba : opt.facts.leq b a = ok true) : a = b := by
  rw [leq_eq] at hab hba; simp only [ok.injEq] at hab hba; rw [leqP_true] at hab
  rcases hab with rfl | ⟨l1, h1, l2, h2, rfl, rfl, e1, e2⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl, hx⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · cases a <;> simp_all [leqP]
  · simp only [leqP, decide_eq_true_eq] at hba
    congr 1 <;> apply IScalar.eq_of_val_eq <;> omega
  all_goals simp_all [leqP]

/-! ## `join` is the least upper bound -/

/-- `join` of two intervals is their hull (whichever branch of the extracted body runs). -/
theorem join_smallint (l1 h1 l2 h2 : Std.I64) :
    opt.facts.join (.SmallInt l1 h1) (.SmallInt l2 h2) =
      ok (.SmallInt (if l1 < l2 then l1 else l2) (if h1 > h2 then h1 else h2)) := by
  unfold opt.facts.join
  rw [leq_smallint_iff, leq_smallint_iff]
  by_cases c1 : l2.val ≤ l1.val ∧ h1.val ≤ h2.val
  · have e1 : ¬ l1 < l2 := by scalar_tac
    have e2 : ¬ h1 > h2 := by scalar_tac
    simp [c1, e1, e2]
  · by_cases c2 : l1.val ≤ l2.val ∧ h2.val ≤ h1.val
    · simp only [c1, c2, decide_false, decide_true, bind_ok, Bool.false_eq_true, ↓reduceIte]
      have e1 : (if l1 < l2 then l1 else l2) = l1 := by
        split
        · rfl
        · apply IScalar.eq_of_val_eq; scalar_tac
      have e2 : (if h1 > h2 then h1 else h2) = h1 := by
        split
        · rfl
        · apply IScalar.eq_of_val_eq; scalar_tac
      rw [e1, e2]; simp
    · simp only [c1, c2, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> simp

theorem leq_smallint (l1 h1 l2 h2 : Std.I64) (h : l2.val ≤ l1.val ∧ h1.val ≤ h2.val) :
    opt.facts.leq (.SmallInt l1 h1) (.SmallInt l2 h2) = ok true := by
  rw [leq_smallint_iff]; simp [h]

/-- Interval hull. -/
def hull (l1 h1 l2 h2 : Std.I64) : VF := .SmallInt (if l1 < l2 then l1 else l2) (if h1 > h2 then h1 else h2)

/-- `join` past its two `leq` tests: two boolean atoms give `Boolean`, anything else `Any`. -/
def joinTail : VF → VF → VF
  | .Atom x, .Atom y => if (x.val = 0 ∨ x.val = 1) ∧ (y.val = 0 ∨ y.val = 1) then .Boolean else .Any
  | _, _ => .Any

/-- Pure closed form of the extracted `join`. -/
def joinP : VF → VF → VF
  | .SmallInt l1 h1, .SmallInt l2 h2 => hull l1 h1 l2 h2
  | a, b => if leqP a b then b else if leqP b a then a else joinTail a b

theorem join_eq (a b : VF) : opt.facts.join a b = ok (joinP a b) := by
  cases a with
  | SmallInt l1 h1 =>
    cases b with
    | SmallInt l2 h2 => exact join_smallint l1 h1 l2 h2
    | _ => simp only [opt.facts.join, leq_eq, joinP, joinTail, leqP, bind_ok, Bool.false_eq_true, ↓reduceIte, decide_false, decide_true]
  | Atom x =>
    cases b with
    | Atom y =>
      simp only [opt.facts.join, leq_eq, joinP, joinTail, leqP, bind_ok, is_bool_atom_eq]
      by_cases e : x = y
      · simp [e]
      · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, Ne.symm e]
        by_cases hx : x.val = 0 ∨ x.val = 1 <;> by_cases hy : y.val = 0 ∨ y.val = 1 <;> simp [hx, hy, joinTail]
    | _ => simp only [opt.facts.join, leq_eq, joinP, joinTail, leqP, bind_ok, is_bool_atom_eq, Bool.false_eq_true, ↓reduceIte, decide_false, decide_true] <;> (try split) <;> simp_all
  | _ => cases b <;> simp only [opt.facts.join, leq_eq, joinP, joinTail, leqP, bind_ok, is_bool_atom_eq,
      Bool.false_eq_true, ↓reduceIte, decide_false, decide_true] <;> (try split) <;> simp_all

theorem hull_upper (l1 h1 l2 h2 : Std.I64) :
    leqP (.SmallInt l1 h1) (hull l1 h1 l2 h2) = true ∧ leqP (.SmallInt l2 h2) (hull l1 h1 l2 h2) = true := by
  simp only [hull, leqP, decide_eq_true_eq]
  constructor <;> constructor <;> split <;> scalar_tac

theorem iteT {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem iteF {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

theorem leqP_refl (a : VF) : leqP a a = true := by cases a <;> simp [leqP]

def boolA (x : Std.U32) : Prop := x.val = 0 ∨ x.val = 1

/-- The five ways `join` can answer. -/
theorem joinP_cases (a b : VF) :
    (joinP a b = b ∧ leqP a b = true) ∨ (joinP a b = a ∧ leqP b a = true) ∨
    (∃ l1 h1 l2 h2, a = .SmallInt l1 h1 ∧ b = .SmallInt l2 h2 ∧ joinP a b = hull l1 h1 l2 h2) ∨
    (∃ x y, a = .Atom x ∧ b = .Atom y ∧ x ≠ y ∧ boolA x ∧ boolA y ∧ joinP a b = .Boolean) ∨
    (joinP a b = .Any ∧ leqP a b = false ∧ leqP b a = false ∧
      (∀ l1 h1 l2 h2, ¬ (a = .SmallInt l1 h1 ∧ b = .SmallInt l2 h2)) ∧
      (∀ x y, a = .Atom x → b = .Atom y → ¬ (boolA x ∧ boolA y))) := by
  by_cases hs : ∃ l1 h1 l2 h2, a = .SmallInt l1 h1 ∧ b = .SmallInt l2 h2
  · obtain ⟨l1, h1, l2, h2, rfl, rfl⟩ := hs
    right; right; left; exact ⟨l1, h1, l2, h2, rfl, rfl, rfl⟩
  have hj : joinP a b = (if leqP a b then b else if leqP b a then a else joinTail a b) := by
    cases a <;> cases b <;> first | exact absurd ⟨_, _, _, _, rfl, rfl⟩ hs | rfl
  rw [hj]
  by_cases h1 : leqP a b = true
  · left; simp [h1]
  by_cases h2 : leqP b a = true
  · right; left; simp [h1, h2]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.not_eq_true] at h1 h2
  right; right; right
  by_cases hat : ∃ x y, a = .Atom x ∧ b = .Atom y
  · obtain ⟨x, y, rfl, rfl⟩ := hat
    have hne : x ≠ y := by intro e; subst e; simp [leqP] at h1
    by_cases hb : boolA x ∧ boolA y
    · left; refine ⟨x, y, rfl, rfl, hne, hb.1, hb.2, ?_⟩
      have hb' := hb; simp only [boolA] at hb'; simp [joinTail, hb']
    · right
      have hb' := hb; simp only [boolA] at hb'
      refine ⟨by simp [joinTail, hb'], by simp_all, by simp_all, ?_, ?_⟩
      · intro _ _ _ _ h; simp at h
      · intro x' y' e1 e2; cases e1; cases e2; exact hb
  · right
    have ht : joinTail a b = .Any := by
      cases a <;> cases b <;> first | exact absurd ⟨_, _, rfl, rfl⟩ hat | rfl
    refine ⟨ht, by simp_all, by simp_all, ?_, ?_⟩
    · intro l1 h1 l2 h2 h; exact hs ⟨_, _, _, _, h⟩
    · intro x y e1 e2; exact absurd ⟨x, y, e1, e2⟩ hat

/-- `join` is an upper bound of both arguments. -/
theorem join_spec (a b : VF) : ∃ j, opt.facts.join a b = ok j ∧
    opt.facts.leq a j = ok true ∧ opt.facts.leq b j = ok true := by
  refine ⟨_, join_eq a b, ?_⟩
  rw [leq_eq, leq_eq]; simp only [ok.injEq]
  rcases joinP_cases a b with ⟨e, h⟩ | ⟨e, h⟩ | ⟨l1, h1, l2, h2, rfl, rfl, e⟩ | ⟨x, y, rfl, rfl, -, hx, hy, e⟩ | ⟨e, -⟩ <;>
    rw [e]
  · exact ⟨h, leqP_refl _⟩
  · exact ⟨leqP_refl _, h⟩
  · exact hull_upper l1 h1 l2 h2
  · simp only [leqP, decide_eq_true_eq]; exact ⟨hx, hy⟩
  · exact ⟨by cases a <;> rfl, by cases b <;> rfl⟩

theorem join_comm (a b : VF) : opt.facts.join a b = opt.facts.join b a := by
  rw [join_eq, join_eq]
  congr 1
  rcases Classical.em (∃ l1 h1 l2 h2, a = .SmallInt l1 h1 ∧ b = .SmallInt l2 h2) with
    ⟨l1, h1, l2, h2, rfl, rfl⟩ | hs
  · simp only [joinP, hull]
    congr 1
    · split <;> split <;> first | rfl | (apply IScalar.eq_of_val_eq; scalar_tac)
    · split <;> split <;> first | rfl | (apply IScalar.eq_of_val_eq; scalar_tac)
  · have hab : ∀ hab : leqP a b = true, ∀ hba : leqP b a = true, a = b := fun hab hba => by
      have := leq_antisymm a b (by rw [leq_eq, hab]) (by rw [leq_eq, hba]); exact this
    rcases joinP_cases a b with ⟨e, h⟩ | ⟨e, h⟩ | ⟨l1, h1, l2, h2, ha, hb, -⟩ | ⟨x, y, rfl, rfl, hne, hx, hy, e⟩ | ⟨e, n1, n2, -, hat⟩
    · rcases joinP_cases b a with ⟨e', h'⟩ | ⟨e', h'⟩ | ⟨_, _, _, _, ha, hb, -⟩ | ⟨_, _, rfl, rfl, -⟩ | ⟨_, n1, n2, -⟩
      · rw [e, e', hab h h']
      · rw [e, e']
      · exact absurd ⟨_, _, _, _, hb, ha⟩ hs
      · simp [leqP] at h; subst h; rfl
      · rw [n2] at h; simp at h
    · rcases joinP_cases b a with ⟨e', h'⟩ | ⟨e', h'⟩ | ⟨_, _, _, _, ha, hb, -⟩ | ⟨_, _, rfl, rfl, -⟩ | ⟨_, n1, n2, -⟩
      · rw [e, e']
      · rw [e, e', hab h' h]
      · exact absurd ⟨_, _, _, _, hb, ha⟩ hs
      · simp [leqP] at h; subst h; rfl
      · rw [n1] at h; simp at h
    · exact absurd ⟨_, _, _, _, ha, hb⟩ hs
    · rw [e]; simp only [joinP, joinTail, leqP, decide_eq_true_eq, hne, Ne.symm hne, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      simp only [boolA] at hx hy; simp [hx, hy]
    · rw [e]
      rcases joinP_cases b a with ⟨e', h'⟩ | ⟨e', h'⟩ | ⟨_, _, _, _, ha, hb, -⟩ | ⟨x, y, rfl, rfl, -, hx, hy, -⟩ | ⟨e', -⟩
      · rw [n2] at h'; simp at h'
      · rw [n1] at h'; simp at h'
      · exact absurd ⟨_, _, _, _, hb, ha⟩ hs
      · exact absurd ⟨hy, hx⟩ (hat y x rfl rfl)
      · rw [e']

theorem join_least (a b c : VF) (hac : opt.facts.leq a c = ok true) (hbc : opt.facts.leq b c = ok true) :
    ∃ j, opt.facts.join a b = ok j ∧ opt.facts.leq j c = ok true := by
  refine ⟨_, join_eq a b, ?_⟩
  rw [leq_eq] at *; simp only [ok.injEq] at *
  rcases joinP_cases a b with ⟨e, h⟩ | ⟨e, h⟩ | ⟨l1, h1, l2, h2, rfl, rfl, e⟩ | ⟨x, y, rfl, rfl, hne, hx, hy, e⟩ | ⟨e, n1, n2, hns, hat⟩ <;>
    rw [e]
  · exact hbc
  · exact hac
  · cases c with
    | Any => rfl
    | SmallInt l3 h3 =>
      simp only [leqP, decide_eq_true_eq] at hac hbc
      simp only [hull, leqP, decide_eq_true_eq]; constructor <;> split <;> scalar_tac
    | _ => simp [leqP] at hac
  · cases c with
    | Any => rfl
    | Boolean => rfl
    | Atom z =>
      simp only [leqP, decide_eq_true_eq] at hac hbc
      exact absurd (hac.trans hbc.symm) hne
    | _ => simp [leqP] at hac
  · cases c with
    | Any => rfl
    | SmallInt l h =>
      cases a <;> simp [leqP] at hac
      cases b <;> simp [leqP] at hbc
      exact absurd ⟨rfl, rfl⟩ (hns _ _ _ _)
    | Atom z =>
      cases a <;> simp [leqP] at hac
      cases b <;> simp [leqP] at hbc
      subst hac; subst hbc; simp [leqP] at n1
    | Boolean =>
      cases a <;> simp [leqP] at hac <;> cases b <;> simp [leqP] at hbc <;>
        first | exact absurd ⟨hac, hbc⟩ (hat _ _ rfl rfl) | simp_all [leqP]
    | _ =>
      cases a <;> simp [leqP] at hac <;> cases b <;> simp [leqP] at hbc <;> simp_all [leqP]

/-- `join` is sound for the concretization. -/
theorem join_sound (a b : VF) (v : V) (hv : gamma a v ∨ gamma b v) :
    ∃ j, opt.facts.join a b = ok j ∧ gamma j v := by
  obtain ⟨j, hj, ha, hb⟩ := join_spec a b
  exact ⟨j, hj, hv.elim (leq_sound a j ha v) (leq_sound b j hb v)⟩

/-! ## `meet` refines soundly -/

/-- If a value satisfies both facts, it satisfies their `meet`. -/
theorem meet_sound (a b : VF) (v : V) (ha : gamma a v) (hb : gamma b v) :
    ∃ m, opt.facts.meet a b = ok m ∧ gamma m v := by
  unfold opt.facts.meet; rw [leq_eq, leq_eq]; simp only [bind_ok]
  by_cases e1 : leqP a b = true
  · rw [iteT e1]; exact ⟨_, rfl, ha⟩
  by_cases e2 : leqP b a = true
  · rw [iteF e1, iteT e2]; exact ⟨_, rfl, hb⟩
  rw [iteF e1, iteF e2]
  cases a <;> cases b <;> first | exact ⟨_, rfl, ha⟩ | exact ⟨_, rfl, hb⟩ | skip
  rename_i l1 h1 l2 h2
  cases v with
  | int z =>
    simp only [gamma] at ha hb
    simp only []
    split <;> split <;> simp only [bind_ok] <;> split <;> simp [gamma] <;> scalar_tac
  | _ => simp [gamma] at ha

/-! ## Interval arithmetic -/

theorem mul_loop (p0 : Std.I64) (ps : Array Std.I64 3#usize) :
    opt.facts.arith_interval_loop p0 p0 ps 0#usize ⦃ r =>
    r.1.val = (ps.val.map (·.val)).foldl min p0.val ∧ r.2.val = (ps.val.map (·.val)).foldl max p0.val ⦄ := by
  unfold opt.facts.arith_interval_loop
  apply loop.spec_decr_nat (fun (x : Std.I64 × Std.I64 × Std.Usize) => 3 - x.2.2.val)
    (fun x => x.2.2.val ≤ 3 ∧ x.1.val = ((ps.val.take x.2.2.val).map (·.val)).foldl min p0.val ∧
       x.2.1.val = ((ps.val.take x.2.2.val).map (·.val)).foldl max p0.val)
  · rintro ⟨lo, hi, k⟩ ⟨hk, hlo, hhi⟩
    simp only at hk hlo hhi
    have hlen : ps.val.length = 3 := by simp
    simp only [opt.facts.arith_interval_loop.body]
    split
    · rename_i hk3
      have hk3' : k.val < 3 := by scalar_tac
      step*
      have ht : ps.val.take (k.val+1) = ps.val.take k.val ++ [ps.val[k.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have e1 : (if i < lo then ok i else ok lo : Result Std.I64) = ok (if i.val < lo.val then i else lo) := by
        split <;> split <;> first | rfl | scalar_tac
      have e2 : (if i > hi then ok i else ok hi : Result Std.I64) = ok (if hi.val < i.val then i else hi) := by
        split <;> split <;> first | rfl | scalar_tac
      rw [e1, e2]
      step*
      simp only [k1_post, ht, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil, ← hlo, ← hhi, i_post]
      refine ⟨by omega, ?_, ?_, by omega⟩ <;> split <;> omega
    · rename_i hk3
      have : k.val = 3 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (by omega)] at hlo hhi
      exact ⟨hlo, hhi⟩
  · simp

def opInt (op : Std.U8) (x y : Int) : Int := if op.val = 0 then x + y else if op.val = 1 then x - y else x * y

theorem bil_lo (a0 a1 b0 b1 x y : Int) (hx0 : a0 ≤ x) (hx1 : x ≤ a1) (hy0 : b0 ≤ y) (hy1 : y ≤ b1) :
    min (min (min (a0*b0) (a0*b1)) (a1*b0)) (a1*b1) ≤ x*y ∧ x*y ≤ max (max (max (a0*b0) (a0*b1)) (a1*b0)) (a1*b1) := by
  have h1 : min (a0*y) (a1*y) ≤ x*y ∧ x*y ≤ max (a0*y) (a1*y) := by
    rcases le_total 0 y with hy | hy
    · constructor
      · exact min_le_of_left_le (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    · constructor
      · exact min_le_of_right_le (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
  have h2 : ∀ a : Int, min (a*b0) (a*b1) ≤ a*y ∧ a*y ≤ max (a*b0) (a*b1) := by
    intro a
    rcases le_total 0 a with ha | ha
    · constructor
      · exact min_le_of_left_le (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    · constructor
      · exact min_le_of_right_le (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
  obtain ⟨h3, h4⟩ := h2 a0
  obtain ⟨h5, h6⟩ := h2 a1
  constructor
  · simp only [min_le_iff, le_min_iff] at *; omega
  · simp only [le_max_iff, max_le_iff] at *; omega

theorem cadd (x y : Std.I64) : match I64.checked_add x y with
    | some z => z.val = x.val + y.val | none => True := by
  have := I64.checked_add_bv_spec x y
  unfold I64.checked_add; split <;> simp_all
theorem csub (x y : Std.I64) : match I64.checked_sub x y with
    | some z => z.val = x.val - y.val | none => True := by
  have := I64.checked_sub_bv_spec x y
  unfold I64.checked_sub; split <;> simp_all
theorem cmul (x y : Std.I64) : match I64.checked_mul x y with
    | some z => z.val = x.val * y.val | none => True := by
  have := I64.checked_mul_bv_spec x y
  unfold I64.checked_mul; split <;> simp_all

theorem arith_interval_sound (op : Std.U8) (a0 a1 b0 b1 : Std.I64) :
    opt.facts.arith_interval op (a0, a1) (b0, b1) ⦃ r => ∀ lo hi, r = some (lo, hi) →
      ∀ x y : Int, a0.val ≤ x → x ≤ a1.val → b0.val ≤ y → y ≤ b1.val →
        lo.val ≤ opInt op x y ∧ opInt op x y ≤ hi.val ⦄ := by
  unfold opt.facts.arith_interval
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  split
  · rename_i hop
    have h1 := cadd a0 b0; have h2 := cadd a1 b1
    have hop' : ∀ x y, opInt op x y = x + y := fun x y => by
      simp only [opInt]; rw [if_pos (by rw [hop]; rfl)]
    simp only [bind_tc_eq, bind_ok]
    cases e1 : a0.checked_add b0 <;> cases e2 : a1.checked_add b1 <;> simp only [WP.spec_ok] <;>
      intro lo hi he <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at he
    rw [e1] at h1; rw [e2] at h2; obtain ⟨rfl, rfl⟩ := he
    intro x y _ _ _ _; rw [hop']; simp only at h1 h2; omega
  · split
    · rename_i hop0 hop
      have h1 := csub a0 b1; have h2 := csub a1 b0
      have hop' : ∀ x y, opInt op x y = x - y := fun x y => by
        simp only [opInt]; rw [if_neg (fun h => hop0 (by scalar_tac)), if_pos (by rw [hop]; rfl)]
      simp only [bind_tc_eq, bind_ok]
      cases e1 : a0.checked_sub b1 <;> cases e2 : a1.checked_sub b0 <;> simp only [WP.spec_ok] <;>
        intro lo hi he <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at he
      rw [e1] at h1; rw [e2] at h2; obtain ⟨rfl, rfl⟩ := he
      intro x y _ _ _ _; rw [hop']; simp only at h1 h2; omega
    · rename_i hop0 hop1
      have h1 := cmul a0 b0; have h2 := cmul a0 b1; have h3 := cmul a1 b0; have h4 := cmul a1 b1
      simp only [bind_tc_eq, bind_ok]
      cases e1 : a0.checked_mul b0 <;> simp
      cases e2 : a0.checked_mul b1 <;> simp
      cases e3 : a1.checked_mul b0 <;> simp
      cases e4 : a1.checked_mul b1 <;> simp
      rename_i p0 p1 p2 p3
      rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
      simp only at h1 h2 h3 h4
      apply WP.spec_bind (mul_loop p0 _)
      rintro ⟨lo, hi⟩ ⟨hlo, hhi⟩
      simp only [uncurry_apply_pair, WP.spec_ok]
      intro lo' hi' he x y hx0 hx1 hy0 hy1
      simp at he; obtain ⟨rfl, rfl⟩ := he
      have hop : opInt op x y = x * y := by
        simp only [opInt]
        have : op.val ≠ 0 := fun h => hop0 (by scalar_tac)
        have : op.val ≠ 1 := fun h => hop1 (by scalar_tac)
        simp [*]
      rw [hop]
      simp only [Array.make, Array.val_from, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hlo hhi
      have := bil_lo a0.val a1.val b0.val b1.val x y hx0 hx1 hy0 hy1
      rw [← h1, ← h2, ← h3, ← h4] at this
      exact ⟨by rw [hlo]; exact this.1, by rw [hhi]; exact this.2⟩

theorem fix_max_spec : opt.facts.FIX_MAX ⦃ m => m.val = 2^59 - 1 ⦄ := by
  unfold opt.facts.FIX_MAX; step*
theorem fix_min_spec : opt.facts.FIX_MIN ⦃ m => m.val = -(2^59) ⦄ := by
  unfold opt.facts.FIX_MIN; step*

theorem small_spec (lo hi : Std.I64) : opt.facts.small lo hi ⦃ r => ∀ f, r = some f →
    f = .SmallInt lo hi ∧ -(2^59) ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ 2^59 - 1 ⦄ := by
  unfold opt.facts.small
  apply WP.spec_bind fix_min_spec
  intro m hm
  split
  · apply WP.spec_bind fix_max_spec
    intro M hM
    split
    · split
      · simp only [WP.spec_ok]; intro f hf; simp at hf; subst hf
        refine ⟨rfl, ?_, ?_, ?_⟩ <;> scalar_tac
      · simp
    · simp
  · simp

/-- **Overflow-check discharge is sound.** If `arith_proven_small op l r` returns a fact, it is
an interval inside the 60-bit fixnum range `[-2^59, 2^59 - 1]` containing `x op y` for every
`x ∈ γ l`, `y ∈ γ r`; in particular `x op y` never overflows a signed 64-bit integer. -/
theorem int_range_eq (a : VF) : opt.facts.int_range a =
    ok (match a with | .SmallInt lo hi => some (lo, hi) | _ => none) := by
  cases a <;> rfl

theorem arith_proven_small_sound (op : Std.U8) (l r : VF) :
    opt.facts.arith_proven_small op l r ⦃ res => ∀ f, res = some f →
      ∃ lo hi, f = .SmallInt lo hi ∧ -(2^59) ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ 2^59 - 1 ∧
        ∀ x y : Int, gamma l (.int x) → gamma r (.int y) →
          lo.val ≤ opInt op x y ∧ opInt op x y ≤ hi.val ⦄ := by
  unfold opt.facts.arith_proven_small
  rw [int_range_eq, int_range_eq]
  simp only [bind_tc_eq, bind_ok]
  by_cases hs : ∃ a0 a1 b0 b1, l = .SmallInt a0 a1 ∧ r = .SmallInt b0 b1
  · obtain ⟨a0, a1, b0, b1, rfl, rfl⟩ := hs
    simp only []
    apply WP.spec_bind (arith_interval_sound op a0 a1 b0 b1)
    intro o ho
    cases o with
    | none => simp
    | some p =>
      obtain ⟨lo, hi⟩ := p
      simp only [uncurry_apply_pair]
      apply WP.spec_mono (small_spec lo hi)
      intro res hres f hf
      obtain ⟨rfl, h1, h2, h3⟩ := hres f hf
      refine ⟨lo, hi, rfl, h1, h2, h3, ?_⟩
      intro x y hx hy
      simp only [gamma] at hx hy
      exact ho lo hi rfl x y hx.1 hx.2 hy.1 hy.2
  · have : (match l with | .SmallInt lo hi => some (lo, hi) | _ => none) = none ∨
        (match r with | .SmallInt lo hi => some (lo, hi) | _ => none) = none := by
      cases l <;> cases r <;> first | exact absurd ⟨_, _, _, _, rfl, rfl⟩ hs | (left; rfl) | (right; rfl)
    rcases this with h | h <;> rw [h]
    · simp only [WP.spec_ok]; intro f hf; cases hf
    · split <;> simp only [WP.spec_ok] <;> intro f hf <;> cases hf

/-- A proven-small result needs integer-range facts for both operands. -/
theorem arith_proven_small_operands (op : Std.U8) (l r : VF) :
    opt.facts.arith_proven_small op l r ⦃ res => ∀ f, res = some f →
      (∃ lo hi, l = .SmallInt lo hi) ∧ (∃ lo hi, r = .SmallInt lo hi) ⦄ := by
  by_cases hs : ∃ a0 a1 b0 b1, l = .SmallInt a0 a1 ∧ r = .SmallInt b0 b1
  · obtain ⟨a0, a1, b0, b1, rfl, rfl⟩ := hs
    apply WP.spec_mono (arith_proven_small_sound op _ _)
    intro _ _ _ _
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · unfold opt.facts.arith_proven_small
    rw [int_range_eq, int_range_eq]
    simp only [bind_tc_eq, bind_ok]
    have : (match l with | .SmallInt lo hi => some (lo, hi) | _ => none) = none ∨
        (match r with | .SmallInt lo hi => some (lo, hi) | _ => none) = none := by
      cases l <;> cases r <;> first | exact absurd ⟨_, _, _, _, rfl, rfl⟩ hs | (left; rfl) | (right; rfl)
    rcases this with h | h <;> rw [h]
    · simp only [WP.spec_ok]; intro f hf; cases hf
    · split <;> simp only [WP.spec_ok] <;> intro f hf <;> cases hf

/-- Corollary: a proven-small arithmetic result fits a signed 64-bit integer. -/
theorem arith_proven_small_no_i64_overflow (op : Std.U8) (l r : VF) :
    opt.facts.arith_proven_small op l r ⦃ res => ∀ f, res = some f →
      ∀ x y : Int, gamma l (.int x) → gamma r (.int y) →
        -(2^63) ≤ opInt op x y ∧ opInt op x y < 2^63 ⦄ := by
  apply WP.spec_mono (arith_proven_small_sound op l r)
  intro res h f hf x y hx hy
  obtain ⟨lo, hi, -, h1, -, h3, h4⟩ := h f hf
  have := h4 x y hx hy
  omega

end BeamcCore.Opt.FactsProofs
