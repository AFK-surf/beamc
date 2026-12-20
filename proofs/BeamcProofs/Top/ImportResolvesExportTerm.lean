import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.ImportResolvesExport
import BeamcProofs.Sim.BeamToSsa.LiftProgram

/-!
# A direct tail call to a function of the program, linked

The lifter's functions are boxed (`function_boxed_of_lift`), so `CoreToFullSsa` lowers a direct
tail call to its callee's entry in the caller's module and to an import of the export naming it in
another module (`term_tailCallDirect_boxed`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

open private directCall callee from BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)

/-- Every function of the lifter's output uses the boxed convention (`lift_function`). -/
theorem function_boxed_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    {i : Nat} {g : ssa.SsaFunction} (gAt : core.functions.val[i]? = some g) : g.conv = .Boxed := by
  obtain ⟨_, _, _, functionsRun, _⟩ := LiftProgram.lift_program_tables lifts
  obtain ⟨-, lifted⟩ := LiftProgram.lift_program_functions_rows functionsRun
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]
      rw [BitVec.toNat_ofNat]
      have := (List.getElem?_eq_some_iff.mp gAt).1
      exact Nat.mod_eq_of_lt (by have := core.functions.property; scalar_tac)⟩
  subst indexVal
  obtain ⟨_, _, run, _⟩ := lifted index g gAt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, boxed, _⟩ := LiftFunction.lift_function_metadata run
  exact boxed

/-- **A direct tail call to a boxed function** lowers to a call of its entry in the caller's module,
or to an import of the export that names it in another module. -/
theorem term_tailCallDirect_boxed {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Opt.Extracted.CoreToFullSsa.Link} {id : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {g : ssa.SsaFunction} {pc : Nat} {ft : FullSsa.Term}
    (found : link.callee id = some (g, pc)) (boxed : g.conv = .Boxed)
    (h : Opt.Extracted.CoreToFullSsa.term f base entry localEntry (.TailCallDirect id args) link = some ft) :
    (g.mod_atom.val = f.mod_atom.val ∧
      ft = .callDirect pc (args.val.map (Opt.Extracted.CoreToFullSsa.operand entry)) .tail) ∨
    (g.mod_atom.val ≠ f.mod_atom.val ∧
      ft = .callImport g.mod_atom.val g.fun_atom.val (args.val.map (Opt.Extracted.CoreToFullSsa.operand entry)) .tail) := by
  have d := Opt.Extracted.CoreToFullSsa.term_tailCallDirect found h
  simp only [directCall, found, Bind.bind, Option.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at d
  split at d
  · cases d
  · simp only [boxed] at d
    split at d
    · rename_i same
      cases d
      exact .inl ⟨same, rfl⟩
    · rename_i other
      split at d
      · cases d
        exact .inr ⟨other, rfl⟩
      · cases d

/-- The link's callee is the function at its index, at its entry in its module's layout. -/
theorem programLink_callee_parts {core : ssa.SsaProgram} {id : ssa.FuncId} {g : ssa.SsaFunction} {pc : Nat}
    (found : (programLink (funIndex := none) core).callee id = some (g, pc)) :
    core.functions.val[id.val]? = some g ∧ g.id.val = id.val ∧
      findEntry (moduleLayout core g.mod_atom.val) id = some pc := by
  change callee core id = some (g, pc) at found
  unfold callee at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨f, fAt, found⟩ := found
  split at found
  · cases found
  · rename_i same
    obtain ⟨pc', entry, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact ⟨fAt, by simpa using same, entry⟩

end BeamcProofs.Top
