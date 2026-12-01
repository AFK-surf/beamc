/- Operand reads, edge selection, and the effect calculated by a machine code group. -/
import BeamcProofs.Sim.SsaToMach.Code

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

def takeEdge {α : Type} (m : Bank α) (b : Nat) (as : List α) : Action α :=
  (readMany m as).elim .stuck (.jump b)

def branchEdge {α : Type} (v : Option Val) (t e : α) : Option α :=
  match v with
  | some (.atom a) =>
    if a = atomTrue then some t else if a = atomFalse then some e else none
  | _ => none

def switchEdge {α : Type} (v : Option Val) (cs : List (Ssa.SwitchKey × Nat × List α))
    (e : Nat × List α) : Option (Nat × List α) :=
  v.map fun x => ((cs.find? (fun c => valEqExact c.1.toVal x)).map Prod.snd).getD e

/-- References that may be read at this point. An untaken edge does not read its arguments. -/
def operands {α : Type} : Control α → List α
  | .jump _ as => as
  | .branch c t e => c :: t.2 ++ e.2
  | .switch c cs e => c :: (cs.flatMap fun k => k.2.2) ++ e.2
  | .run (.run as _) => as
  | .run (.charge _) => []

/-- `Except.error cost` marks a reduction check. Other effects use `Except.ok`. -/
def eval {α : Type} (m : Bank α) : Control α → Except Nat (Action α)
  | .jump b as => .ok (takeEdge m b as)
  | .branch c t e => .ok ((branchEdge (m c) t e).elim .stuck fun (b, as) => takeEdge m b as)
  | .switch c cs e => .ok ((switchEdge (m c) cs e).elim .stuck fun (b, as) => takeEdge m b as)
  | .run (.run as f) => .ok ((readMany m as).elim .stuck f)
  | .run (.charge k) => .error k

private theorem takeEdge_map {α β : Type} (f : α → β) {s : Bank α} {m : Bank β}
    (b : Nat) (as : List α) (h : ∀ a ∈ as, m (f a) = s a) :
    takeEdge m b (as.map f) = (takeEdge s b as).map f := by
  unfold takeEdge
  rw [readMany_map f as h]
  cases readMany s as <;> rfl

/-- Renaming a code group's operands to their assigned locations preserves its effect. -/
theorem eval_map {α β : Type} (f : α → β) {s : Bank α} {m : Bank β}
    (c : Control α) (h : ∀ x ∈ operands c, m (f x) = s x) :
    eval m (c.map f) = (eval s c).map (Action.map f) := by
  cases c with
  | jump b as =>
    simp only [Control.map, eval]
    exact congrArg Except.ok (takeEdge_map f b as h)
  | branch c t e =>
    obtain ⟨b, as⟩ := t
    obtain ⟨d, bs⟩ := e
    have ht := takeEdge_map f b as (s := s) (m := m) (fun a ha => h a (by simp [operands, ha]))
    have he := takeEdge_map f d bs (s := s) (m := m) (fun a ha => h a (by simp [operands, ha]))
    simp only [Control.map, eval, h c (by simp [operands])]
    cases hv : s c with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      case atom a =>
        by_cases htrue : a = atomTrue
        · simpa [branchEdge, htrue, Except.map] using congrArg (Except.ok (ε := Nat)) ht
        · by_cases hfalse : a = atomFalse
          · simpa [branchEdge, htrue, hfalse, atomTrue, atomFalse, Except.map] using congrArg (Except.ok (ε := Nat)) he
          · simp [branchEdge, htrue, hfalse, Except.map, Action.map]
  | switch c cs e =>
    obtain ⟨d, bs⟩ := e
    simp only [Control.map, eval, h c (by simp [operands])]
    cases hv : s c with
    | none => rfl
    | some v =>
      have hf : List.find? (fun k => valEqExact k.1.toVal v)
          (cs.map fun k : Ssa.SwitchKey × Nat × List α => (k.1, k.2.1, k.2.2.map f)) =
          (cs.find? (fun k => valEqExact k.1.toVal v)).map
            (fun k => (k.1, k.2.1, k.2.2.map f)) := by
        rw [List.find?_map]
        rfl
      simp only [switchEdge, Option.map_some, hf]
      cases hfind : cs.find? (fun k => valEqExact k.1.toVal v) with
      | none =>
        exact congrArg Except.ok (takeEdge_map f d bs (fun x hx => h x (by simp [operands, hx])))
      | some k =>
        obtain ⟨key, b, as⟩ := k
        have hk := List.mem_of_find?_eq_some hfind
        exact congrArg Except.ok (takeEdge_map f b as (fun x hx => h x (by
          simp only [operands, List.mem_cons, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inr ⟨(key, b, as), hk, hx⟩))))
  | run p =>
    cases p with
    | charge k => rfl
    | run as op =>
      simp only [Control.map, Packet.map, eval, readMany_map f as h]
      cases readMany s as <;> rfl

end BeamcProofs.Sim.SsaToMach
