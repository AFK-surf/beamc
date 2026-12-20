import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-!
# A reference program has no handler

The reference projection lowers no `CatchValue` or `GetException` row, and every row of a lifted
function is lowered (`linked_rows_at`), so no block of a function of a reference program is a
handler: `exceptionTarget` names none. A caught site (a primitive with a handler edge) therefore
lives only in an extended program (F-B #1632; used by the float, record and `bs_match` sites).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- A reference program has no handler rows: the reference lowering has no `CatchValue` or
`GetException` row, and every row of a lifted function is lowered. -/
theorem reference_no_handler {core : ssa.SsaProgram} {external : Exports} {old : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat}
    (run : LiftSsaExt.program core external funIndex = some (.reference old)) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base) {edge : ssa.BlockId}
    {handler : LiftSsaExt.ExceptionTarget} (caught : LiftSsaExt.exceptionTarget f base edge = some handler) :
    False := by
  have rows := LiftSsaExt.linked_rows_at run member placed
  have bad : ∀ (row : Nat) (source : ssa.SsaBlock), f.blocks.val[row]? = some source → ∀ ins rest,
      LiftSsaExt.afterReductionHeader source.instrs.val = ins :: rest →
      (∃ d a, ins = .Prim d .CatchValue a none ∨ ins = .Prim d .GetException a none) → False := by
    intro row source at' ins rest head ⟨d, a, shape⟩
    obtain ⟨_, _, _, _, _, lowered⟩ := rows row source at'
    have mem : ins ∈ source.instrs.val := by
      have : ins ∈ LiftSsaExt.afterReductionHeader source.instrs.val := by rw [head]; exact List.mem_cons_self ..
      exact (List.dropWhile_suffix _).subset this
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨actual, low, _⟩ := lowered i ins hi
    rcases shape with rfl | rfl <;>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at low
  unfold LiftSsaExt.exceptionTarget at caught
  obtain ⟨kind, hk, _⟩ := Option.bind_eq_some_iff.mp caught
  unfold LiftSsaExt.handlerAt at hk
  obtain ⟨source, at', hk⟩ := Option.bind_eq_some_iff.mp hk
  split at hk
  · exact bad _ _ at' _ _ (by assumption) ⟨_, _, .inl rfl⟩
  · exact bad _ _ at' _ _ (by assumption) ⟨_, _, .inr rfl⟩
  · split at hk
    · obtain ⟨landing, la, hk⟩ := Option.bind_eq_some_iff.mp hk
      split at hk
      · exact bad _ _ la _ _ (by assumption) ⟨_, _, .inr rfl⟩
      · cases hk
    · cases hk
  · cases hk

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
