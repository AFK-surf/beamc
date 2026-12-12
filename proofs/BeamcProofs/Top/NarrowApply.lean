/-
`F0NoApply` (E1, C3 ruling 12-12): a lifted program the narrow certified build keeps
(`Narrow.KeptProgram`: no `CallApply`, no `TailCallApply`) translates to a linked program
(`LiftSsaExt.program`) with no `callApply` row, plain or caught (`LiftMixed.ApplyFetch`).

The translation is inverted level by level: a `callApply` row is the translation of a
`CallApply` instruction (`CoreToFullSsa.instr`, or `LiftSsaExt.instr` with an exception edge,
`caughtCall`) or of a `TailCallApply` terminator (`CoreToFullSsa.term`), of a block of a function
of the program.
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.Narrow
import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.Narrow

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open private placeFunctions moduleLayout moduleCode directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ### Instructions and terminators -/

/-- A `callApply` control row translates a `CallApply` instruction. -/
theorem instr_callApply {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId} {i : BeamcCore.Opt.ssa.SsaInstr}
    {link : CoreToFullSsa.Link} {mo fo : FullSsa.Operand} {args : List FullSsa.Operand}
    {mode : CallMode}
    (h : CoreToFullSsa.instr f base entry i link = some (.control (.callApply mo fo args mode))) :
    ∃ d m n a e, i = .CallApply d m n a e := by
  cases i
  case CallApply d m n a e => exact ⟨d, m, n, a, e, rfl⟩
  all_goals
    exfalso
    unfold CoreToFullSsa.instr at h
    repeat (first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          Option.pure_def, Option.some.injEq, reduceCtorEq, exists_false, and_false,
          false_and] at h; done)
      | (split at h <;> try simp_all)
      | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h)
      | simp_all)

/-- A `callApply` terminator translates a `TailCallApply`. -/
theorem term_callApply {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId} {local' : BeamcCore.Opt.ssa.FuncId → Option Nat}
    {t : BeamcCore.Opt.ssa.SsaTerm} {link : CoreToFullSsa.Link} {mo fo : FullSsa.Operand}
    {args : List FullSsa.Operand} {mode : CallMode}
    (h : CoreToFullSsa.term f base entry local' t link = some (.callApply mo fo args mode)) :
    ∃ m n a, t = .TailCallApply m n a := by
  cases t
  case TailCallApply m n a => exact ⟨m, n, a, rfl⟩
  all_goals
    exfalso
    unfold CoreToFullSsa.term at h
    repeat (first
      | (split at h <;> try simp_all)
      | simp_all [directCall, Option.bind_eq_some_iff, Option.map_eq_some_iff])

end BeamcProofs.Top.Narrow
