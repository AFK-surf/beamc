import BeamcProofs.Sim.BeamToSsa.LiftBinaryReadRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

/-- Accepted construction descriptors translate to the same FullSSA primitive
at every PC, with the operands and ordinary failure PC from the function layout. -/
theorem binary_create_row {f : ssa.SsaFunction} {names : CoreToFullSsa.ExtCtx} {base pc : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {unit : U32}
    {segments : alloc.vec.Vec ssa.BsSegment} {translated : List BinSegment}
    {dsts args : alloc.vec.Vec ssa.ValId} {failure : ssa.BlockId} {target : ssa.SsaBlock}
    (recognized : LiftSsaExt.prim names (.BsCreateBin unit segments) =
      some (.reference (.bsCreateBin translated)))
    (found : f.blocks.val[failure.val]? = some target) (empty : target.params.val = [])
    (ordinary : LiftSsaExt.handlerAt f failure = none) :
    let block := FullSsa.Block.prim ⟨.bsCreateBin translated,
      args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry),
      some (CoreToFullSsa.blockPc f base failure.val)⟩
    LiftSsaExt.instr names f base entry (.Prim dsts (.BsCreateBin unit segments) args (some failure))
      link = some (.reference block) ∧ lowerBlock (.reference block) pc = some block := by
  exact ⟨LiftSsaExt.binary_create_instruction
    (LiftSsaExt.primitiveWithOperands_of_prim _ recognized) found empty ordinary, rfl⟩

def binaryCreateProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId)
    (result onMiss : ssa.ValId) : ssa.SsaProgram :=
  let missId : ssa.BlockId := 1#u32
  let ins := ssa.SsaInstr.Prim (alloc.vec.Vec.from [result] (by scalar_tac))
    (.BsCreateBin unit segments) args (some missId)
  let entry := { b with
    id := 0#u32
    instrs := alloc.vec.Vec.from [ins] (by scalar_tac)
    term := .Return (alloc.vec.Vec.from [result] (by scalar_tac)) }
  let miss : ssa.SsaBlock := ⟨missId, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac))⟩
  let code := { f with blocks := alloc.vec.Vec.from [entry, miss] (by scalar_tac) }
  { p with functions := alloc.vec.Vec.from [code] (by scalar_tac) }

/-- Link a construction with arbitrary accepted descriptors and SSA argument
slots. Both returns are present in the installed rows, and the ordinary
failure continuation lands at PC 2. -/
theorem binary_create_link_with_operands (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (segments : alloc.vec.Vec ssa.BsSegment)
    (args : alloc.vec.Vec ssa.ValId) (result onMiss : ssa.ValId) {translated : List BinSegment}
    {operands : List FullSsa.Operand}
    (projected : LiftSsaExt.primitiveWithOperands (.ofProgram p) (.BsCreateBin unit segments)
      (args.val.map (CoreToFullSsa.operand b.params.val)) =
      some (.reference (.bsCreateBin translated), operands)) :
    let core := binaryCreateProgram p f b unit segments args result onMiss
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin translated, operands,
          [CoreToFullSsa.slot b.params.val result], some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) := by
  intro core
  let failure : ssa.BlockId := 1#u32
  let ins := ssa.SsaInstr.Prim (alloc.vec.Vec.from [result] (by scalar_tac))
    (.BsCreateBin unit segments) args (some failure)
  let entry := { b with
    id := 0#u32
    instrs := alloc.vec.Vec.from [ins] (by scalar_tac)
    term := .Return (alloc.vec.Vec.from [result] (by scalar_tac)) }
  let miss : ssa.SsaBlock := ⟨failure, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac))⟩
  let code := { f with blocks := alloc.vec.Vec.from [entry, miss] (by scalar_tac) }
  have atMiss : code.blocks.val[failure.val]? = some miss := rfl
  have ordinary : LiftSsaExt.handlerAt code failure = none := rfl
  have lowered := LiftSsaExt.binary_create_instruction (base := 0) (entry := entry.params.val)
    (link := CoreToFullSsa.programLink (funIndex := none) core) (dsts := alloc.vec.Vec.from [result] (by scalar_tac))
    (args := args) projected atMiss rfl ordinary
  exact singleton_primitive_branch_link (p := core) (f := code) (entry := entry) (miss := miss)
    (external := external) rfl rfl rfl rfl rfl rfl rfl lowered

theorem binary_create_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (segments : alloc.vec.Vec ssa.BsSegment)
    (args : alloc.vec.Vec ssa.ValId) (result onMiss : ssa.ValId) {translated : List BinSegment}
    (recognized : LiftSsaExt.prim (.ofProgram p) (.BsCreateBin unit segments) =
      some (.reference (.bsCreateBin translated))) :
    let core := binaryCreateProgram p f b unit segments args result onMiss
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin translated, args.val.map (CoreToFullSsa.operand b.params.val),
          [CoreToFullSsa.slot b.params.val result], some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) :=
  binary_create_link_with_operands p f b external unit segments args result onMiss
    (LiftSsaExt.primitiveWithOperands_of_prim _ recognized)

/-- The production order for a dynamic integer followed by a binary is
value/size, then value/size. The segment units and four slots are arbitrary. -/
theorem integer_binary_create_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit intUnit binUnit : U32) (little : Bool)
    (integer intSize binary binSize result onMiss : ssa.ValId) :
    let segments : alloc.vec.Vec ssa.BsSegment := alloc.vec.Vec.from
      [⟨.Integer, intUnit, if little then 2#u32 else 0#u32, alloc.vec.Vec.new _⟩,
       ⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)
    let args := alloc.vec.Vec.from [integer, intSize, binary, binSize] (by scalar_tac)
    let core := binaryCreateProgram p f b unit segments args result onMiss
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin
          [.integer (.fromOperand intUnit.val) (if little then .little else .big),
           .bits (.fromOperand binUnit.val)],
          args.val.map (CoreToFullSsa.operand b.params.val), [CoreToFullSsa.slot b.params.val result],
          some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) := by
  intro segments args core
  exact binary_create_link p f b external unit segments args result onMiss (by cases little <;> rfl)

end BeamcProofs.Sim.BeamToSsa.LiftVertical
