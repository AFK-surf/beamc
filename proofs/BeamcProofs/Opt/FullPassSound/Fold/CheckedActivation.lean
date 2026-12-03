import BeamcProofs.Opt.FullPassSound.Fold.CheckedResume
import BeamcProofs.Opt.FullPassSound.Fold.CheckedParameterWrite
import BeamcProofs.Opt.FullPassSound.Fold.ExecutablePath

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open Licm (SourcePoint)
open FactsCheckProofs (BlockOK InstrOK EdgesOK)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {values : Slice witness.ValFact}
  {runtime : Runtime World} {defs : alloc.vec.Vec opt.cfg.DefSite}

/-- At a block entry, only the block parameters can enter scope there. -/
private theorem reference_parameter_at_entry {here : SourcePoint f} {id : ssa.ValId}
    (rows : f.blocks.val.length ≤ 2 ^ 32) (entry : here.column = 0)
    (writer : ReferenceWriteSite f base id (here.pc base)) :
    id ∈ here.block.params.val := by
  obtain ⟨row, offset, block, destinations, atRow, atOffset, member, pc⟩ := writer
  change (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? =
    some destinations at atOffset
  have rowFits := (List.getElem?_eq_some_iff.mp atRow).1.trans_le rows
  let rowId : U32 := UScalar.ofNatCore row (by
    simpa only [UScalarTy.U32_numBits_eq] using rowFits)
  have rowValue : rowId.val = row := UScalar.ofNatCore_val_eq ..
  have offsetFits : offset ≤ block.instrs.val.length := by
    have bound := (List.getElem?_eq_some_iff.mp atOffset).1
    simp only [List.length_cons, List.length_map] at bound
    omega
  let written : SourcePoint f := ⟨rowId, block, by rwa [rowValue], offset, offsetFits⟩
  have atSame : written.pc base = here.pc base := by
    dsimp only [SourcePoint.pc, written]
    rw [rowValue]
    exact pc.symm
  have positions := SourcePoint.pc_injective atSame
  have sameBlock : block = here.block := congrArg SourcePoint.block positions
  have offsets : offset = 0 := (congrArg SourcePoint.column positions).trans entry
  subst block offset
  exact (Option.some.inj atOffset).symm ▸ member

/-- During checked execution we retain the proof that the exact row is
marked and the facts of its initialized in-scope values. -/
structure CheckedActivation (code : ReferenceFunctionCode program f base) (values : Slice witness.ValFact)
    (defs : Slice opt.cfg.DefSite) (state : State World) where
  point : SourcePoint f
  pc : point.pc base = state.frame.point.pc
  executable : Relation.ReflTransGen (ExecutableEdge f defs values) 0 point.row.val
  known : ScopedFacts code values state.frame.point.pc state.frame.regs

theorem CheckedActivation.entry {process : Process World} {args : List FullVal}
    (known : ScopedFacts code values base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs) (stack : List Continuation) :
    Nonempty (CheckedActivation code values defs.deref
      { State.initial ⟨f.mod_atom.val, base⟩ process args with stack }) := by
  have entry : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  exact ⟨⟨⟨0#u32, code.entry, entry, 0, Nat.zero_le _⟩, rfl, .refl, known⟩⟩

/-- Carry facts and executability across one actual activation transfer.
The source checker supplies the selected terminator's edge comparisons and
the fact of any successful sequential instruction result. -/
theorem CheckedActivation.move_with_checks
    {table : alloc.vec.Vec witness.ValFact}
    {before after : State World} {writes : List Nat} {process : Process World}
    {args : List FullVal} {callers : List Continuation}
    (active : CheckedActivation code table.deref defs.deref before)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (arms : EdgesOK f defs.deref table.deref active.point.block.term)
    (history : ReferenceRun code.cfg runtime program process args callers before)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (commits : ∀ {opcode : ssa.SsaInstr},
      active.point.block.instrs.val[active.point.column]? = some opcode →
      after.frame.point.pc = active.point.pc base + 1 →
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs) :
    Nonempty (CheckedActivation code table.deref defs.deref after) := by
  have exactEdge : code.cfg.edge (active.point.pc base) after.frame.point.pc writes := by
    rw [active.pc]
    exact edge
  obtain ⟨next, nextPc, shape⟩ := Licm.ReferenceFunctionCode.source_transfer code active.point exactEdge
  refine ⟨⟨next, nextPc, ?_, ?_⟩⟩
  · rcases shape with ⟨row, _, _⟩ | ⟨_, _, opcode, atOpcode, escaped, _⟩ |
      ⟨_, terminal, normal, _⟩
    · rw [row]
      exact active.executable
    · have side : opt.ir.instr_side_exit opcode = ok (some next.row) := by
        rw [← escaped]
        cases opcode <;> rfl
      exact active.executable.tail ⟨(List.getElem?_eq_some_iff.mp next.atRow).1,
        active.point.block, active.point.atRow,
        .inl ⟨opcode, List.mem_of_getElem? atOpcode, next.row, rfl, side⟩⟩
    · have origins : ComparisonOrigins f f := fun row opcode _ => ⟨_, row, opcode⟩
      have known {id fact value} (scope : ReferenceValueInScope code id before.frame.point.pc)
          (read : (operand code.entry.params.val id).read before.frame.regs = some value)
          (obtained : opt.facts.get table.deref id = ok fact) :
          FactsProofs.gamma fact (factValue value) := by
        rw [FactsCheckProofs.get_eq] at obtained
        cases Result.ok_injective obtained
        exact active.known scope read
      have feasible : TakenArmFeasible f defs.deref table.deref code.entry.params.val
          before.frame.regs active.point.block.term :=
        reference_taken_arm_feasible code active.point verified rows fits edgesFit definitions
          origins active.pc.symm terminal history known
      exact active.executable.tail (reference_executable_term code active.point next history.functionRun.inModule
        active.pc.symm nextPc.symm terminal normal transfer arms feasible)
  · rcases shape with ⟨row, column, opcode, atOpcode, _⟩ |
      ⟨entry, emptyWrites, _, _, _, noParams⟩ | ⟨entry, terminal, normal, written⟩
    · have adjacent : after.frame.point.pc = active.point.pc base + 1 := by
        rw [← nextPc]
        simp only [SourcePoint.pc, row, column, Nat.add_assoc]
      exact fun {_ _} scope read => commits atOpcode adjacent scope read
    · refine fun {_ _} scope read => ScopedFacts.move active.known edge transfer.registers.registers ?_ scope read
      intro id value _ refreshed observed
      rcases refreshed with writer | stored
      · rw [← nextPc] at writer
        have parameter := reference_parameter_at_entry rows entry writer
        simp [noParams] at parameter
      · simp [emptyWrites] at stored
    · have sourceAddress : before.frame.point.pc =
          blockPc f base active.point.row.val + active.point.block.instrs.val.length := by
        rw [← active.pc, SourcePoint.pc, terminal]
      have targetAddress : after.frame.point.pc = blockPc f base next.row.val := by
        rw [← nextPc, SourcePoint.pc, entry, Nat.add_zero]
      refine fun {_ _} scope read => ScopedFacts.move active.known edge transfer.registers.registers ?_ scope read
      intro id value _ replaced observed
      have parameter : id ∈ next.block.params.val := by
        rcases replaced with writer | stored
        · rw [← nextPc] at writer
          exact reference_parameter_at_entry rows entry writer
        · rw [written] at stored
          obtain ⟨other, member, found⟩ := List.mem_map.mp stored
          cases CoreToFullSsa.slot_injective code.entry.params.val found
          exact member
      obtain ⟨index, inside, found⟩ := List.mem_iff_getElem.mp parameter
      have indexFits := next.block.params.slice.property
      let k : Usize := UScalar.ofNatCore index (by scalar_tac)
      have kAt : k.val = index := UScalar.ofNatCore_val_eq ..
      exact checked_reference_parameter_write verified fits rows edgesFit definitions history sourceAddress
        next.atRow targetAddress normal transfer arms active.known
        (k := k) (kAt.symm ▸ List.getElem?_eq_some_iff.mpr ⟨inside, found⟩) observed

/-- Carry facts and executability together across one activation transfer.
Ordinary branch writes use the checked refinement of the selected arm.
A side exit carries the existing facts to a parameter-free entry. -/
theorem CheckedActivation.move
    {core : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    {before after : State World} {writes : List Nat} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {seen : Nat → Prop}
    (active : CheckedActivation code table.deref defs.deref before)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (functionAt : core.functions.val[fi.val]? = some f)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (accepted : InterfProofs.bmem facts.accepted fi.val = true)
    (walked : ExecutableRun f defs.deref table.deref seen [])
    (blocks : ∀ {row block}, f.blocks.val[row]? = some block → seen row →
      BlockOK core fi.val block defs.deref facts)
    (history : ReferenceRun code.cfg runtime program process args callers before)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (commits : ∀ {opcode : ssa.SsaInstr},
      active.point.block.instrs.val[active.point.column]? = some opcode →
      InstrOK core fi.val opcode facts →
      after.frame.point.pc = active.point.pc base + 1 →
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs) :
    Nonempty (CheckedActivation code table.deref defs.deref after) := by
  have entry : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have seenRow := walked.covers (List.getElem?_eq_some_iff.mp entry).1 active.executable
  have checked := blocks active.point.atRow seenRow
  obtain ⟨actual, actualTable, atFunction, atTable, arms⟩ := checked.2.1 accepted
  cases Option.some.inj (atFunction.symm.trans functionAt)
  cases Option.some.inj (atTable.symm.trans tableAt)
  refine active.move_with_checks verified rows fits edgesFit definitions arms history edge transfer ?_
  intro opcode atOpcode adjacent id value scope read
  have inside := List.getElem?_eq_some_iff.mp atOpcode
  exact commits atOpcode (inside.2 ▸ checked.1 active.point.column inside.1) adjacent scope read

end BeamcProofs.Opt.FullPassSound.Fold
