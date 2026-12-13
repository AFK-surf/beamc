import BeamcProofs.Ssa.VerifyCommon

/-! Small tactics for reading extracted `do` blocks off `= ok` (certcheck soundness, P2 / V2 12-13).

* `peel_bind h` — `h : (do let x ← e; k x) = ok y` becomes `h : k x = ok y` (the value of `e` and its
  equation are kept as anonymous hypotheses).
* `peel_bind h as ⟨a, b, c⟩ with he` — the same for a tuple-pattern `let (a, b, c) ← e`: the
  pattern destructures the bound value, so the continuation's `match` on it reduces (Aeneas emits
  `let (a, b, c) ← e; k` as a `match` on the bound value, which `dsimp` / `split` cannot open while
  the value is a variable); `he : e = ok (a, b, c)`.
* `ok_inj h` — `h : ok a = ok b` (or with `cont` / `done` / pairs) into its component equations
  (`Result` is an ITree, so `cases h` fails with a dependent-elimination error). -/

open Aeneas Aeneas.Std Result ControlFlow

syntax (name := peelBind) "peel_bind " ident (" as " rcasesPat)? (" with " ident)? : tactic

macro_rules (kind := peelBind)
  | `(tactic| peel_bind $h:ident as $p:rcasesPat with $e:ident) =>
    `(tactic| (obtain ⟨$p, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try dsimp only at $h:ident))
  | `(tactic| peel_bind $h:ident as $p:rcasesPat) =>
    `(tactic| (obtain ⟨$p, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try dsimp only at $h:ident))
  | `(tactic| peel_bind $h:ident with $e:ident) =>
    `(tactic| (obtain ⟨_, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try dsimp only at $h:ident))
  | `(tactic| peel_bind $h:ident) =>
    `(tactic| (obtain ⟨_, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try dsimp only at $h:ident))

macro "ok_inj " h:ident : tactic =>
  `(tactic| simp only [Result.ok.injEq, ControlFlow.cont.injEq, ControlFlow.done.injEq,
      Prod.mk.injEq, reduceCtorEq] at $h:ident)
