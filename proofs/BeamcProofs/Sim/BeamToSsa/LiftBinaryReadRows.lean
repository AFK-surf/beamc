import BeamcProofs.Sim.BeamToSsa.LiftExtendedRaise
import BeamcProofs.Sim.BeamToSsa.LiftLinkedRowCoverage

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted

local macro "liftLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId)))

local macro "unfold_lift " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId))
  `(tactic| unfold $actual:ident)

open private getInteger from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A bit read's reference primitive produces no Boolean, so its result has one representation. -/
theorem bit_read_rep {names : CoreToFullSsa.ExtCtx} {kind : ssa.BsKind} {unit flags : U32} {op : Prim}
    (recognized : LiftSsaExt.prim names (.BsGet kind unit flags) = some (.reference op))
    (f : ssa.SsaFunction) (dsts : List ssa.ValId) : CoreToFullSsa.resultRep f dsts op = op := by
  cases op
  case isFloat =>
    exfalso
    cases kind <;>
      simp [LiftSsaExt.prim, CoreToFullSsa.prim, getInteger, LiftSsaExt.getFloat] at recognized <;>
      split at recognized <;> simp_all
  case bsEnsureAtLeast =>
    exfalso
    cases kind <;>
      simp [LiftSsaExt.prim, CoreToFullSsa.prim, getInteger, LiftSsaExt.getFloat] at recognized <;>
      split at recognized <;> simp_all
  all_goals rfl

/-- An extended binary or integer read with a supported primitive and an
ordinary failure continuation lowers at every PC. The computed slots and
failure address come from the actual CoreSSA function layout. -/
theorem bit_read_row {f : ssa.SsaFunction} {names : CoreToFullSsa.ExtCtx} {base pc : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {kind : ssa.BsKind} {unit flags : U32}
    {dsts args : alloc.vec.Vec ssa.ValId} {failure : ssa.BlockId} {target : ssa.SsaBlock} {op : Prim}
    (recognized : LiftSsaExt.prim names (.BsGet kind unit flags) = some (.reference op))
    (found : f.blocks.val[failure.val]? = some target) (empty : target.params.val = [])
    (ordinary : LiftSsaExt.handlerAt f failure = none) :
    let block := FullSsa.Block.prim ⟨op, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base failure.val)⟩
    LiftSsaExt.instr names f base entry (.Prim dsts (.BsGet kind unit flags) args (some failure))
      link = some (.reference block) ∧ lowerBlock (.reference block) pc = some block := by
  have next := LiftSsaExt.continuation_some (base := base) found empty
  have noHandler : LiftSsaExt.exceptionTarget f base failure = none := by
    simp [LiftSsaExt.exceptionTarget, ordinary]
  have notCall : BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.Prim dsts (.BsGet kind unit flags) args (some failure)) = none := rfl
  refine ⟨?_, rfl⟩
  simp only [LiftSsaExt.instr, notCall, CoreToFullSsa.instr, CoreToFullSsa.prim,
    LiftSsaExt.primitiveWithOperands_of_prim _ recognized, next]
  unfold_lift primitiveBlock
  simp [noHandler, bit_read_rep recognized, -CoreToFullSsa.resultRep]

/-- Link an actual single-function program with a primitive at entry and
distinct success and failure return rows. The caller supplies the ordinary
primitive translation and standard rejection for the same production row. -/
theorem singleton_primitive_branch_link {p : ssa.SsaProgram} {f : ssa.SsaFunction}
    {entry miss : ssa.SsaBlock} {external : Exports} {i : ssa.SsaInstr}
    {body : FullSsa.PrimBlock} {result onMiss : ssa.ValId}
    (functions : p.functions.val = [f]) (blocks : f.blocks.val = [entry, miss])
    (entryInstr : entry.instrs.val = [i]) (missInstr : miss.instrs.val = [])
    (entryTerm : entry.term = .Return (alloc.vec.Vec.from [result] (by scalar_tac)))
    (missTerm : miss.term = .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac)))
    (standard : CoreToFullSsa.instr f 0 entry.params.val i (CoreToFullSsa.programLink (funIndex := none) p) = none)
    (extended : LiftSsaExt.instr (.ofProgram p) f 0 entry.params.val i
      (CoreToFullSsa.programLink (funIndex := none) p) = some (.reference (.prim body))) :
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) p external = some (.extended tables rows) ∧
      LinkedFunctionRows p ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim body)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand entry.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand entry.params.val onMiss]))) := by
  have rejected : CoreToFullSsa.function f 0 (fun _ => none) (CoreToFullSsa.programLink (funIndex := none) p) = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, entryInstr, standard]
  let returned : FullSsa.Block := .control (.retMany [CoreToFullSsa.operand entry.params.val result])
  let missed : FullSsa.Block := .control (.retMany [CoreToFullSsa.operand entry.params.val onMiss])
  have entryCode : (liftLowering block) (.ofProgram p) f 0 entry.params.val
      (CoreToFullSsa.programLink (funIndex := none) p) entry =
      some [.reference (.prim body), .reference returned] := by
    unfold_lift block
    simp [entryInstr, extended, entryTerm]
    rfl
  have missCode : (liftLowering block) (.ofProgram p) f 0 entry.params.val
      (CoreToFullSsa.programLink (funIndex := none) p) miss = some [.reference missed] := by
    unfold_lift block
    simp [missInstr, missTerm]
    rfl
  let code := ([.prim body, returned, missed].map LiftSsaExt.Block.reference).toArray
  have lowered : LiftSsaExt.function (.ofProgram p) f 0 (CoreToFullSsa.programLink (funIndex := none) p) =
      some code := by
    simp [LiftSsaExt.function, blocks, entryCode, missCode, code]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : code[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    rw [show code = List.toArray (List.map LiftSsaExt.Block.reference [.prim body, returned, missed]) from rfl,
      List.getElem?_toArray, List.getElem?_map] at fetched
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
    rfl
  obtain ⟨tables, installed, linked, covered, installedCode⟩ :=
    singleton_extended_link functions rejected lowered coverage
  have atPc (pc : Nat) : (LiftSsaExt.Program.extended tables installed).fetch ⟨f.mod_atom.val, pc⟩ =
      code[pc]? := by
    change (installed f.mod_atom.val)[pc]? = code[pc]?
    rw [installedCode]
  exact ⟨tables, installed, linked, (extended_representable_iff linked).mp covered, atPc 0, atPc 1, atPc 2⟩

/-- Construct a successful extended link with a dynamic binary extraction.
The success and failure edges return different SSA operands. Program
metadata, argument slots, sizes and the binary unit are symbolic. -/
theorem binary_read_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (context size result onMiss : ssa.ValId) :
    let failure : ssa.BlockId := 1#u32
    let read := ssa.SsaInstr.Prim (alloc.vec.Vec.from [result] (by scalar_tac))
      (.BsGet .Binary unit 0#u32) (alloc.vec.Vec.from [context, size] (by scalar_tac)) (some failure)
    let entry := { b with
      instrs := alloc.vec.Vec.from [read] (by scalar_tac)
      term := .Return (alloc.vec.Vec.from [result] (by scalar_tac)) }
    let miss : ssa.SsaBlock := ⟨failure, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac))⟩
    let code := { f with blocks := alloc.vec.Vec.from [entry, miss] (by scalar_tac) }
    let core := { p with functions := alloc.vec.Vec.from [code] (by scalar_tac) }
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsGetBinary unit.val, [CoreToFullSsa.operand b.params.val context,
          CoreToFullSsa.operand b.params.val size], [CoreToFullSsa.slot b.params.val result], some 2⟩)) := by
  intro failure read entry miss code core
  have atMiss : code.blocks.val[failure.val]? = some miss := rfl
  have ordinary : LiftSsaExt.handlerAt code failure = none := rfl
  have recognized : LiftSsaExt.prim (.ofProgram core) (.BsGet .Binary unit 0#u32) =
      some (.reference (.bsGetBinary unit.val)) := rfl
  let head : FullSsa.Block := .prim ⟨.bsGetBinary unit.val, [CoreToFullSsa.operand b.params.val context,
    CoreToFullSsa.operand b.params.val size], [CoreToFullSsa.slot b.params.val result], some 2⟩
  have loweredRead : LiftSsaExt.instr (.ofProgram core) code 0 entry.params.val read
      (CoreToFullSsa.programLink (funIndex := none) core) = some (.reference head) := by
    have translated := (bit_read_row (pc := 0) (base := 0) (entry := entry.params.val)
      (link := CoreToFullSsa.programLink (funIndex := none) core) (dsts := alloc.vec.Vec.from [result] (by scalar_tac))
      (args := alloc.vec.Vec.from [context, size] (by scalar_tac)) recognized atMiss rfl ordinary).1
    change _ = some (LiftSsaExt.Block.reference (.prim ⟨.bsGetBinary unit.val,
      [CoreToFullSsa.operand b.params.val context, CoreToFullSsa.operand b.params.val size],
      [CoreToFullSsa.slot b.params.val result], some (CoreToFullSsa.blockPc code 0 failure.val)⟩))
      at translated
    have address : CoreToFullSsa.blockPc code 0 failure.val = 2 := rfl
    simpa only [address, head] using translated
  have rejectedRead : CoreToFullSsa.instr code 0 entry.params.val read
      (CoreToFullSsa.programLink (funIndex := none) core) = none := rfl
  obtain ⟨tables, rows, linked, covered, initial, _⟩ :=
    singleton_primitive_branch_link (p := core) (f := code) (entry := entry) (miss := miss)
      (external := external) (result := result) (onMiss := onMiss)
      rfl rfl rfl rfl rfl rfl rejectedRead loweredRead
  exact ⟨tables, rows, linked, covered, initial⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical
