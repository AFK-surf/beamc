import BeamcProofs.SsaSym.Extracted

/-!
# The src decisions a step records (DECIDE-SOUND; F-A)

The src walk pushes `(node, holds)` on `decided` when `justifies` accepts it: at a fallible row, at a branch's edge, at
each case of a switch. `Decides` says such an entry is true of the src run; `NewDec` that every entry a step added is.
The step theorems of rule 8 conclude `NewDec`, since only the run they build shows that the condition has a value; the
run invariant `Ok` takes it from there (`Ok.dec`).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcProofs.SsaSym

/-- The recorded decision `p = (node, holds)` is true: `node` is a `Fails` node or a `Bool` value with that value. -/
def Decides (ar : Arena) (E : Env) (p : U32 × Bool) : Prop :=
  denoteFails ar E p.1.val = some p.2 ∨ denote ar E p.1.val = some (.bool p.2)

theorem Decides.fails {ar : Arena} {E : Env} {n : U32} {b : Bool} (h : denoteFails ar E n.val = some b) :
    Decides ar E (n, b) := .inl h

theorem Decides.value {ar : Arena} {E : Env} {n : U32} {b : Bool} (h : denote ar E n.val = some (.bool b)) :
    Decides ar E (n, b) := .inr h

/-- A true decision stays true when the arena grows. -/
theorem Decides.prefix {ar ar' : Arena} {E : Env} {p : U32 × Bool} (pre : ar <+: ar') (h : Decides ar E p) :
    Decides ar' E p := by
  have lt : p.1.val < ar.length := by
    by_contra hn
    have e : ar[p.1.val]? = none := List.getElem?_eq_none (by omega)
    rcases h with h | h
    · simp [denoteFails, e] at h
    · rw [denote.eq_def, e] at h; simp at h
  rcases h with h | h
  · exact .inl (by rw [denoteFails_prefix E pre lt]; exact h)
  · exact .inr (by rw [denote_prefix E pre _ lt]; exact h)

/-- Every src decision recorded in `q` and not in `p` is true. -/
def NewDec (ar : Arena) (E : Env) (p q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∀ d ∈ q.decided.val, d ∈ p.decided.val ∨ Decides ar E d

variable {ar ar' : Arena} {E : Env} {p q r : BeamcCore.CertCheck.certcheck_mach.path_check.P}

theorem NewDec.of_eq (h : q.decided = p.decided) : NewDec ar E p q :=
  fun d hd => .inl (by rw [← h]; exact hd)

theorem NewDec.of_push {x : U32 × Bool} (h : q.decided.val = p.decided.val ++ [x]) (hx : Decides ar E x) :
    NewDec ar E p q := fun d hd => by
  rw [h] at hd
  rcases List.mem_append.mp hd with hd | hd
  · exact .inl hd
  · obtain rfl := List.mem_singleton.mp hd
    exact .inr hx

theorem NewDec.trans (h : NewDec ar E p q) (h' : NewDec ar E q r) : NewDec ar E p r := fun d hd =>
  (h' d hd).elim (h d) .inr

theorem NewDec.prefix (pre : ar <+: ar') (h : NewDec ar E p q) : NewDec ar' E p q := fun d hd =>
  (h d hd).imp id (Decides.prefix pre)

/-- `NewDec` reads the records only through `decided`. -/
theorem NewDec.congr {p' q' : BeamcCore.CertCheck.certcheck_mach.path_check.P} (hp : p'.decided = p.decided)
    (hq : q'.decided = q.decided) (h : NewDec ar E p q) : NewDec ar E p' q' := fun d hd => by
  rw [hp]; exact h d (by rw [← hq]; exact hd)

end BeamcProofs.SsaSym.Ext
