import BeamcProofs.Sim.BeamToSsa.LiftVertical

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

-- Unfold the two actual linker implementations without making their helpers public.
local elab "referenceLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

local elab "extendedLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

local elab "unfold_linker" helper:term : tactic => do
  let .const declaration _ ← Lean.Elab.Tactic.elabTerm helper none
    | Lean.throwError "expected a linker declaration"
  Lean.Elab.Tactic.unfoldTarget declaration

/-- Install one function from its actual extended translation. A failed
standard translation selects the extended linker, and the installed rows
agree with the function's local coverage at base zero. -/
theorem singleton_extended_link {p : ssa.SsaProgram} {f : ssa.SsaFunction}
    {external : Exports} {code : Array LiftSsaExt.Block}
    (functions : p.functions.val = [f])
    (rejectedFunction : CoreToFullSsa.function f 0 (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) p) = none)
    (lowered : LiftSsaExt.function (.ofProgram p) f 0 (CoreToFullSsa.programLink (funIndex := none) p) = some code)
    (coverage : ∀ offset row, code[offset]? = some row → (lowerBlock row offset).isSome) :
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) p external = some (.extended tables rows) ∧
      Representable (.extended tables rows) ∧ rows f.mod_atom.val = code := by
  have onlyModule : (p.functions.val.map (·.mod_atom.val)).eraseDups = [f.mod_atom.val] := by
    rw [functions]
    rfl
  have layout : (referenceLowering% moduleLayout) p f.mod_atom.val = [(f, 0)] := by
    unfold_linker (referenceLowering% moduleLayout)
    simp [functions]
    rfl
  have rejectedModule : (referenceLowering% moduleCode) p (CoreToFullSsa.programLink (funIndex := none) p)
      f.mod_atom.val = none := by
    unfold_linker (referenceLowering% moduleCode)
    simp [layout, rejectedFunction]
  have rejected : CoreToFullSsa.program (funIndex := none) p external = none := by
    simp [CoreToFullSsa.program, onlyModule, rejectedModule]
  have moduleCode : (extendedLowering% moduleCode) p f.mod_atom.val none =
      some (f.mod_atom.val, code) := by
    unfold_linker (extendedLowering% moduleCode)
    simp [layout, lowered]
  unfold LiftSsaExt.program
  rw [rejected]
  change ∃ tables rows, (extendedLowering% extendedProgram) p external none = some (.extended tables rows) ∧ _
  unfold_linker (extendedLowering% extendedProgram)
  simp only [onlyModule, List.mapM_cons, moduleCode, List.mapM_nil, pure]
  refine ⟨_, _, rfl, ?_, by simp [List.lookup]⟩
  intro point row fetched
  change (([(f.mod_atom.val, code)].lookup point.modAtom).getD #[])[point.pc]? = some row at fetched
  by_cases same : f.mod_atom.val = point.modAtom
  · exact coverage _ _ (by simpa [List.lookup, ← same] using fetched)
  · simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm same)] at fetched

/-- A function with any reference instruction prefix and a fixed-class raise
has a representable extended link. The result includes the actual raise PC
and operand, with all program metadata and external exports left symbolic. -/
theorem singleton_raise_link {p : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {external : Exports} {tag : U64} {kind : ExcClass}
    {reason : ssa.ValId} {earlier : List FullSsa.Block}
    (functions : p.functions.val = [f]) (blocks : f.blocks.val = [b])
    (terminal : b.term = .Raise tag reason) (accepted : LiftSsaExt.exceptionClass tag = some kind)
    (body : b.instrs.val.mapM (fun i => LiftSsaExt.instr (.ofProgram p) f 0 b.params.val
      i (CoreToFullSsa.programLink (funIndex := none) p)) = some (earlier.map LiftSsaExt.Block.reference)) :
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) p external = some (.extended tables rows) ∧
      Representable (.extended tables rows) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, earlier.length⟩ =
        some (.reference (.control (.throwException kind
          (CoreToFullSsa.operand b.params.val reason) (.constant .nil)))) := by
  let raise : FullSsa.Block := .control (.throwException kind
    (CoreToFullSsa.operand b.params.val reason) (.constant .nil))
  have rejectedBlock : CoreToFullSsa.block f 0 b.params.val (fun _ => none) b
      (CoreToFullSsa.programLink (funIndex := none) p) = none := by
    simp [CoreToFullSsa.block, terminal, CoreToFullSsa.term]
  have rejectedFunction : CoreToFullSsa.function f 0 (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) p) = none := by
    simp [CoreToFullSsa.function, blocks, rejectedBlock]
  let code := ((earlier ++ [raise]).map LiftSsaExt.Block.reference).toArray
  have loweredBlock : (extendedLowering% block) (.ofProgram p) f 0 b.params.val
      (CoreToFullSsa.programLink (funIndex := none) p) b = some (earlier.map LiftSsaExt.Block.reference ++ [.reference raise]) := by
    unfold_linker (extendedLowering% block)
    simp [body, terminal, LiftSsaExt.termBlock, LiftSsaExt.term, accepted, raise]
  have lowered : LiftSsaExt.function (.ofProgram p) f 0 (CoreToFullSsa.programLink (funIndex := none) p) =
      some code := by
    simp [LiftSsaExt.function, blocks, loweredBlock, code]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (read : code[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    rw [show code = ((earlier ++ [raise]).map LiftSsaExt.Block.reference).toArray from rfl,
      List.getElem?_toArray, List.getElem?_map] at read
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
    rfl
  obtain ⟨tables, rows, linked, covered, installed⟩ :=
    singleton_extended_link (external := external) functions rejectedFunction lowered coverage
  refine ⟨tables, rows, linked, covered, ?_⟩
  change (rows f.mod_atom.val)[earlier.length]? = some (.reference raise)
  rw [installed]
  simp [code]

/-- A reduction check followed by a raise constructs a nonempty linked
instance for arbitrary metadata, reason slot and valid exception class. -/
theorem reduction_raise_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (cost : U32) (tag : U64) (reason : ssa.ValId) {kind : ExcClass}
    (accepted : LiftSsaExt.exceptionClass tag = some kind) :
    let block := { b with
      instrs := alloc.vec.Vec.from [.RedsCheck cost] (by scalar_tac)
      term := .Raise tag reason }
    let code := { f with blocks := alloc.vec.Vec.from [block] (by scalar_tac) }
    let core := { p with functions := alloc.vec.Vec.from [code] (by scalar_tac) }
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      Representable (.extended tables rows) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.throwException kind
          (CoreToFullSsa.operand b.params.val reason) (.constant .nil)))) := by
  intro block code core
  have check : LiftSsaExt.instr (.ofProgram core) code 0 block.params.val (.RedsCheck cost)
      (CoreToFullSsa.programLink (funIndex := none) core) = some (.reference (.control (.checkReductions cost.val))) :=
    LiftSsaExt.instr_reference rfl rfl
  exact singleton_raise_link (p := core) (f := code) (b := block)
    (earlier := [.control (.checkReductions cost.val)]) rfl rfl rfl accepted
    (by change List.mapM _ [ssa.SsaInstr.RedsCheck cost] = _; simp [check])

end BeamcProofs.Sim.BeamToSsa.LiftVertical
