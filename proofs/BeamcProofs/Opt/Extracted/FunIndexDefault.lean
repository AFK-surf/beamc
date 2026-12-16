import Lean

/-! Transitional (FUNINDEX-DEFAULT-DELETE census, removed in the same PR): fills an omitted
`funIndex` with `none` and reports the call site. -/

open Lean Elab Tactic in
elab "funindex_default" : tactic => do
  logInfo m!"FUNINDEX-DEFAULT"
  evalTactic (← `(tactic| exact none))
