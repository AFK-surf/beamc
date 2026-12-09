import BeamcProofs.Sim.BeamToSsa.LiftExtendedRaise
import BeamcProofs.Sim.BeamToSsa.LiftLinkedRowCoverage

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted

local macro "coreLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

local macro "liftLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId)))

local macro "unfold_lift " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId))
  `(tactic| unfold $actual:ident)

/-- An extended binary or integer read with a supported primitive and an
ordinary failure continuation lowers at every PC. The computed slots and
failure address come from the actual CoreSSA function layout. -/
theorem bit_read_row {f : ssa.SsaFunction} {names : List String} {base pc : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {kind : ssa.BsKind} {unit flags : U32}
    {dsts args : alloc.vec.Vec ssa.ValId} {failure : ssa.BlockId} {target : ssa.SsaBlock} {op : Prim}
    (recognized : LiftSsaExt.prim names (.BsGet kind unit flags) = some (.reference op))
    (found : f.blocks.val[failure.val]? = some target) (empty : target.params.val = [])
    (ordinary : LiftSsaExt.handlerAt f failure = none) :
    let block := FullSsa.Block.prim ⟨op, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base failure.val)⟩
    LiftSsaExt.instr names f base entry (.Prim dsts (.BsGet kind unit flags) args (some failure))
      link = some (.reference block) ∧ lowerBlock (.reference block) pc = some block := by
  have next : (coreLowering continuation) f base (some failure) =
      some (some (CoreToFullSsa.blockPc f base failure.val)) := by
    change (do
      let b ← f.blocks.val[failure.val]?
      if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base failure.val)) else none) = _
    simp [found, empty]
  have noHandler : LiftSsaExt.exceptionTarget f base failure = none := by
    simp [LiftSsaExt.exceptionTarget, ordinary]
  have notCall : (liftLowering callEdge) (.Prim dsts (.BsGet kind unit flags) args (some failure)) = none := rfl
  refine ⟨?_, rfl⟩
  simp only [LiftSsaExt.instr, notCall, CoreToFullSsa.instr, CoreToFullSsa.prim, recognized, next]
  unfold_lift primitiveBlock
  simp [noHandler]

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
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsGetBinary unit.val, [CoreToFullSsa.operand b.params.val context,
          CoreToFullSsa.operand b.params.val size], [CoreToFullSsa.slot b.params.val result], some 2⟩)) := by
  intro failure read entry miss code core
  have atMiss : code.blocks.val[failure.val]? = some miss := rfl
  have ordinary : LiftSsaExt.handlerAt code failure = none := rfl
  have recognized : LiftSsaExt.prim core.atom_table.val (.BsGet .Binary unit 0#u32) =
      some (.reference (.bsGetBinary unit.val)) := rfl
  let head : FullSsa.Block := .prim ⟨.bsGetBinary unit.val, [CoreToFullSsa.operand b.params.val context,
    CoreToFullSsa.operand b.params.val size], [CoreToFullSsa.slot b.params.val result], some 2⟩
  have loweredRead : LiftSsaExt.instr core.atom_table.val code 0 entry.params.val read
      (CoreToFullSsa.programLink core) = some (.reference head) := by
    have translated := (bit_read_row (pc := 0) (base := 0) (entry := entry.params.val)
      (link := CoreToFullSsa.programLink core) (dsts := alloc.vec.Vec.from [result] (by scalar_tac))
      (args := alloc.vec.Vec.from [context, size] (by scalar_tac)) recognized atMiss rfl ordinary).1
    change _ = some (LiftSsaExt.Block.reference (.prim ⟨.bsGetBinary unit.val,
      [CoreToFullSsa.operand b.params.val context, CoreToFullSsa.operand b.params.val size],
      [CoreToFullSsa.slot b.params.val result], some (CoreToFullSsa.blockPc code 0 failure.val)⟩))
      at translated
    have address : CoreToFullSsa.blockPc code 0 failure.val = 2 := rfl
    simpa only [address, head] using translated
  have rejectedRead : CoreToFullSsa.instr code 0 entry.params.val read
      (CoreToFullSsa.programLink core) = none := rfl
  have blocks : code.blocks.val = [entry, miss] := rfl
  have entryRead : entry.instrs.val = [read] := rfl
  have missRead : miss.instrs.val = [] := rfl
  have rejected : CoreToFullSsa.function code 0 (fun _ => none) (CoreToFullSsa.programLink core) = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, entryRead, rejectedRead]
  let returned : FullSsa.Block := .control (.retMany [CoreToFullSsa.operand b.params.val result])
  let missed : FullSsa.Block := .control (.retMany [CoreToFullSsa.operand b.params.val onMiss])
  have entryCode : (liftLowering block) core.atom_table.val code 0 entry.params.val
      (CoreToFullSsa.programLink core) entry = some [.reference head, .reference returned] := by
    unfold_lift block
    simp [entryRead, loweredRead]
    rfl
  have missCode : (liftLowering block) core.atom_table.val code 0 entry.params.val
      (CoreToFullSsa.programLink core) miss = some [.reference missed] := by
    unfold_lift block
    simp [missRead]
    rfl
  let rows : Array LiftSsaExt.Block := #[.reference head, .reference returned, .reference missed]
  have lowered : LiftSsaExt.function core.atom_table.val code 0
      (CoreToFullSsa.programLink core) = some rows := by
    simp [LiftSsaExt.function, blocks, entryCode, missCode]
    rfl
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : rows[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    rcases offset with _ | _ | _ | offset
    · cases Option.some.inj fetched
      rfl
    · cases Option.some.inj fetched
      rfl
    · cases Option.some.inj fetched
      rfl
    · have width : rows.size = 3 := rfl
      rw [Array.getElem?_eq_none (by omega : rows.size ≤ offset + 1 + 1 + 1)] at fetched
      cases fetched
  obtain ⟨tables, installed, linked, covered, installedCode⟩ :=
    singleton_extended_link (p := core) (f := code) (external := external) rfl rejected lowered coverage
  refine ⟨tables, installed, linked, (extended_representable_iff linked).mp covered, ?_⟩
  change (installed f.mod_atom.val)[0]? = some (.reference head)
  change installed f.mod_atom.val = rows at installedCode
  rw [installedCode]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftVertical
