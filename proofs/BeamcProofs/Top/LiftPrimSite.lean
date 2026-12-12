import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! The linked row of a primitive at a frame placement (`LinkedLift.primitive_site`), for every
family that closes `LocalStepSite.fallibleValues` / `fallibleJump` / `caughtValues` (binary, map,
record, bif).

`FramePlacement.fetch_data_instruction` covers rows without an exception or failure edge. A
primitive with a fail label is remapped by compaction (`set_instr_edge`): its failure block id
moves to the dense numbering, every other field is kept. -/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftPrimSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- Compaction keeps a primitive row except for its failure block, which moves to the dense id. -/
theorem set_prim_edge {ids : Slice U32} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId} {updated : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.Prim dsts op args fail) ids = ok updated) :
    ∃ moved : Option ssa.BlockId, updated = .Prim dsts op args moved ∧ (fail = none ↔ moved = none) := by
  cases fail with
  | none =>
    simp only [ssa.verify.set_instr_edge] at run
    exact ⟨none, (Result.ok_injective run).symm, Iff.rfl⟩
  | some b =>
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
    obtain ⟨i1, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    exact ⟨some i1, (Result.ok_injective run).symm, by simp⟩

/-- **The linked primitive row at a placement.** A primitive the lifter emitted `i` rows after the
placement's prefix is linked at `t.point.pc + i`, as the program's lowering of the same primitive
with its failure block renumbered by compaction. -/
theorem FramePlacement.fetch_prim_instruction {core : ssa.SsaProgram} {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args fail)) :
    ∃ (moved : Option ssa.BlockId) (body : LiftSsaExt.Block), (fail = none ↔ moved = none) ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args moved) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, same⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, setEdge⟩ := same _ _ emitted
  obtain ⟨renumbered, rfl, noneIff⟩ := set_prim_edge setEdge
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + i + shift = site.offset + i := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨renumbered, body, noneIff, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched

/-- The primitives with their own lowering arm in `LiftSsaExt.instr` (calls through `callEdge`,
handler landings, the NIF marker, Boolean tests). Every other primitive takes the general arm. -/
def specialArm : ssa.PrimOp → Bool
  | .Bif .. | .GetException | .CatchValue | .NifStart | .HasMapFields | .BsMatchString ..
  | .BsEqual .. | .IsTaggedTuple .. | .IsFunctionArity | .IsNativeRecord .. | .IsRecordAccessible .. =>
    true
  | .TypeTest .Integer | .TypeTest .Number | .TypeTest .Pid | .TypeTest .Reference | .TypeTest .Port
  | .TypeTest .Binary | .TypeTest .Bitstring | .TypeTest .List | .TypeTest .Function
  | .TypeTest .Boolean | .TypeTest .AnyNativeRecord => true
  | _ => false

/-- A primitive block is a caught primitive (on a handler edge) or a `PrimitiveBlock`. -/
theorem primitiveBlock_shape (f : ssa.SsaFunction) (base : Nat) (top : LiftSsaExt.Primitive)
    (operands : List FullSsa.Operand) (writes : List Nat) (raw : Option ssa.BlockId)
    (lowered : Option Nat) :
    (∃ handler, raw.bind (CoreToFullSsa.exceptionTarget f base) = some handler ∧
      primitiveBlock f base top operands writes raw lowered = .caughtPrimitive top operands writes handler) ∨
    (raw.bind (CoreToFullSsa.exceptionTarget f base) = none ∧
      LiftSsaExt.PrimitiveBlock top operands writes lowered
        (primitiveBlock f base top operands writes raw lowered)) := by
  unfold primitiveBlock
  split
  · rename_i handler caught
    exact .inl ⟨handler, caught, rfl⟩
  · rename_i uncaught
    refine .inr ⟨uncaught, ?_⟩
    split
    · exact .reference _ _ _ _
    · exact .extended _ _ _ _

/-- **The extended lowering of a general primitive row.** Either the old translation
(`CoreToFullSsa.prim`, in its destination representation) or the extended one
(`primitiveWithOperands`), with the failure continuation of the row's own fail block. -/
theorem instr_general_prim {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {dsts args : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {fail : Option ssa.BlockId} {body : LiftSsaExt.Block}
    (general : specialArm op = false)
    (lowered : LiftSsaExt.instr names f base entry (.Prim dsts op args fail) link = some body) :
    ∃ top operands exit,
      ((∃ old, CoreToFullSsa.prim op = some old ∧
          top = .reference (CoreToFullSsa.resultRep f dsts.val old) ∧
          operands = args.val.map (CoreToFullSsa.operand entry)) ∨
        (CoreToFullSsa.prim op = none ∧
          LiftSsaExt.primitiveWithOperands names op (args.val.map (CoreToFullSsa.operand entry)) =
            some (top, operands))) ∧
      continuation f base fail = some exit ∧
      body = primitiveBlock f base top operands (dsts.val.map (CoreToFullSsa.slot entry)) fail exit := by
  have noCall : CoreToFullSsa.callEdge (.Prim dsts op args fail) = none := by
    cases fail <;> cases op <;> (try cases ‹ssa.TypeTest›) <;> simp_all [CoreToFullSsa.callEdge, specialArm]
  cases old : CoreToFullSsa.prim op with
  | some translated =>
    simp only [LiftSsaExt.instr, noCall] at lowered
    cases exit : continuation f base fail with
    | some exitPc =>
      have core : CoreToFullSsa.instr f base entry (.Prim dsts op args fail) link =
          some (.prim ⟨CoreToFullSsa.resultRep f dsts.val translated,
            args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), exitPc⟩) := by
        cases op <;> (try cases ‹ssa.TypeTest›) <;> simp_all [CoreToFullSsa.instr, specialArm]
      rw [core] at lowered
      refine ⟨_, _, exitPc, .inl ⟨translated, rfl, rfl, rfl⟩, rfl, ?_⟩
      exact (Option.some.inj lowered).symm
    | none =>
      exfalso
      have core : CoreToFullSsa.instr f base entry (.Prim dsts op args fail) link = none := by
        cases op <;> (try cases ‹ssa.TypeTest›) <;> simp_all [CoreToFullSsa.instr, specialArm]
      rw [core] at lowered
      cases op <;> (try cases ‹ssa.TypeTest›) <;> simp [specialArm] at general <;>
        simp_all [LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim]
  | none =>
    have core : CoreToFullSsa.instr f base entry (.Prim dsts op args fail) link = none := by
      cases op <;> (try cases ‹ssa.TypeTest›) <;> simp_all [CoreToFullSsa.instr, specialArm]
    have general_eq : LiftSsaExt.instr names f base entry (.Prim dsts op args fail) link =
        (do
          let (top, operands) ← LiftSsaExt.primitiveWithOperands names op
            (args.val.map (CoreToFullSsa.operand entry))
          let failure ← continuation f base fail
          return primitiveBlock f base top operands (dsts.val.map (CoreToFullSsa.slot entry)) fail failure) := by
      simp only [LiftSsaExt.instr, noCall, core]
      cases op <;> (try cases ‹ssa.TypeTest›) <;> simp [specialArm] at general <;> rfl
    rw [general_eq] at lowered
    obtain ⟨⟨top, operands⟩, translated, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨exitPc, exit, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    exact ⟨top, operands, exitPc, .inr ⟨rfl, translated⟩, exit, (Option.some.inj lowered).symm⟩

/-- The reference lowering of a general primitive row: the old translation, never caught. -/
theorem core_instr_general_prim {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId} {body : FullSsa.Block}
    (general : specialArm op = false)
    (lowered : CoreToFullSsa.instr f base entry (.Prim dsts op args fail) link = some body) :
    ∃ old exit, CoreToFullSsa.prim op = some old ∧ continuation f base fail = some exit ∧
      body = .prim ⟨CoreToFullSsa.resultRep f dsts.val old, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), exit⟩ := by
  cases op <;> (try cases ‹ssa.TypeTest›) <;> simp [specialArm] at general <;>
    simp only [CoreToFullSsa.instr] at lowered <;>
    (obtain ⟨old, translated, lowered⟩ := Option.bind_eq_some_iff.mp lowered
     obtain ⟨exit, continued, lowered⟩ := Option.bind_eq_some_iff.mp lowered
     exact ⟨old, exit, translated, continued, (Option.some.inj lowered).symm⟩)

/-- **`LinkedLift.primitive_site`: the linked primitive row at a placement**, in the shape the
`fallibleValues` / `fallibleJump` / `caughtValues` premises consume. A general primitive emitted `i`
rows after the placement's prefix is fetched at `t.point.pc + i` as a caught primitive (its renumbered
fail block is a handler) or as a `PrimitiveBlock`, with the old (`CoreToFullSsa.prim`) or extended
(`primitiveWithOperands`) translation, its operands and its destination slots. -/
theorem FramePlacement.primitive_site {core : ssa.SsaProgram} {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {i : Nat}
    (general : specialArm op = false)
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args fail)) :
    ∃ (top : LiftSsaExt.Primitive) (operands : List FullSsa.Operand),
      ((∃ old, CoreToFullSsa.prim op = some old ∧
          top = .reference (CoreToFullSsa.resultRep site.fn dsts.val old) ∧
          operands = args.val.map (CoreToFullSsa.operand site.entry.params.val)) ∨
        (CoreToFullSsa.prim op = none ∧
          LiftSsaExt.primitiveWithOperands (.ofProgram core) op
            (args.val.map (CoreToFullSsa.operand site.entry.params.val)) = some (top, operands))) ∧
      ((∃ handler, program.fetch { t.point with pc := t.point.pc + i } =
          some (.caughtPrimitive top operands (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler)) ∨
        (∃ lowered body, program.fetch { t.point with pc := t.point.pc + i } = some body ∧
          LiftSsaExt.PrimitiveBlock top operands
            (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) lowered body ∧
          (fail = none → lowered = none))) := by
  obtain ⟨moved, body, noneIff, translated, fetched⟩ :=
    BeamcProofs.Top.LiftPrimSite.FramePlacement.fetch_prim_instruction site projected
      (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emitted
  cases program with
  | reference code =>
    simp only [LiftSsaExt.Program.lowerInstr, Option.map_eq_some_iff] at translated
    obtain ⟨old, coreLowered, rfl⟩ := translated
    obtain ⟨translatedOp, exit, known, continued, rfl⟩ := core_instr_general_prim general coreLowered
    refine ⟨_, _, .inl ⟨translatedOp, known, rfl, rfl⟩, .inr ⟨exit, _, fetched, .reference _ _ _ _, ?_⟩⟩
    intro none
    rw [noneIff.mp none] at continued
    exact (Option.some.inj continued).symm
  | extended tables blocks =>
    simp only [LiftSsaExt.Program.lowerInstr] at translated
    obtain ⟨top, operands, exit, which, continued, rfl⟩ := instr_general_prim general translated
    refine ⟨top, operands, which, ?_⟩
    rcases primitiveBlock_shape site.fn site.base top operands
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) moved exit with
      ⟨handler, _, caught⟩ | ⟨_, shape⟩
    · exact .inl ⟨handler, caught ▸ fetched⟩
    · refine .inr ⟨exit, _, fetched, shape, ?_⟩
      intro none
      rw [noneIff.mp none] at continued
      exact (Option.some.inj continued).symm

end BeamcProofs.Top.LiftPrimSite
