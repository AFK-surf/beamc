import BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame
import BeamcProofs.Sim.BeamToSsa.LiftGuard

namespace BeamcProofs.Sim.BeamToSsa.LiftData

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok)
open ProgramSimulation (Steps)

/-- The data operations emitted after resolving the source operands. Each
result name comes from production allocation, or an existing register in SWAP. -/
inductive Instruction where
  | cons (head tail dst : ssa.ValId)
  | tuple (args : alloc.vec.Vec ssa.ValId) (dst : ssa.ValId)
  | tupleElement (src : ssa.ValId) (field : U32) (dst : ssa.ValId)
  | consElement (head : Bool) (src dst : ssa.ValId)
  | splitCons (src head tail : ssa.ValId)
  | swap (left right : ssa.ValId)

def Instruction.opcode : Instruction → U16
  | .cons .. => 69#u16
  | .tuple .. => 164#u16
  | .tupleElement .. => 66#u16
  | .consElement head .. => if head then 162#u16 else 163#u16
  | .splitCons .. => 65#u16
  | .swap .. => 169#u16

def Instruction.emitted : Instruction → List ssa.SsaInstr
  | .cons head tail dst => [.MakeCons dst head tail]
  | .tuple args dst => [.MakeTuple dst args false]
  | .tupleElement src field dst => [.TupleGet dst src field]
  | .consElement head src dst => [if head then .ConsHead dst src else .ConsTail dst src]
  | .splitCons src head tail => [.ConsHead head src, .ConsTail tail src]
  | .swap .. => []

/-- Actual emissions and register writes after the operand reads. Allocation
does not modify the active block, so this starts at the fully allocated state. -/
inductive Writes (input : LiftInput) (index : Usize) : FnLift → FnLift → Prop
  | done (state) : Writes input index state state
  | next {before middle after : FnLift} {dst : beam.BeamArg} {value : ssa.ValId} :
      FnLift.write before input dst value index = ok (.Ok (), middle) →
      Writes input index middle after → Writes input index before after

inductive Emits : FnLift → List ssa.SsaInstr → FnLift → Prop
  | done (state) : Emits state [] state
  | next {before middle after : FnLift} {ins : ssa.SsaInstr} {rest : List ssa.SsaInstr} :
      FnLift.emit before ins = ok middle → Emits middle rest after → Emits before (ins :: rest) after

structure Emission (input : LiftInput) (index : Usize) (after : FnLift) (op : Instruction) where
  allocated : FnLift
  written : FnLift
  emits : Emits allocated op.emitted written
  writes : Writes input index written after

private theorem write_shape {input : LiftInput} {index : Usize} {before after : FnLift}
    {dst : beam.BeamArg} {value : ssa.ValId}
    (run : FnLift.write before input dst value index = ok (.Ok (), after)) :
    after = { before with regs := after.regs } := by
  unfold FnLift.write at run
  obtain ⟨slot, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases slot with
  | none =>
    obtain ⟨_, _, failed⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective failed)).1
  | some slot =>
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective done
    rfl

private theorem Writes.code {input : LiftInput} {index : Usize} {before after : FnLift}
    (writes : Writes input index before after) :
    after.cur = before.cur ∧ after.blocks = before.blocks := by
  induction writes with
  | done => exact ⟨rfl, rfl⟩
  | next put _ ih =>
    have shape := write_shape put
    have curEq := congrArg FnLift.cur shape
    have blocksEq := congrArg FnLift.blocks shape
    exact ⟨ih.1.trans curEq, ih.2.trans blocksEq⟩

private theorem Emits.row {before after : FnLift} {instructions : List ssa.SsaInstr}
    (emits : Emits before instructions after) {active : U32} {row : ssa.SsaBlock}
    (atBlock : before.cur = some active) (atRow : before.blocks.val[active.val]? = some row) :
    ∃ result : ssa.SsaBlock, after.cur = some active ∧ after.blocks.val[active.val]? = some result ∧
      result.instrs.val = row.instrs.val ++ instructions := by
  induction emits generalizing row with
  | done => exact ⟨row, atBlock, atRow, (List.append_nil _).symm⟩
  | @next before middle after ins rest emitted _ ih =>
    obtain ⟨fields, blocks⟩ := LiftLiteral.emit_fields emitted
    rw [atBlock] at blocks
    obtain ⟨original, body, indexed, updated, appended⟩ := blocks
    rw [atRow] at indexed
    obtain rfl := Option.some.inj indexed
    have here : middle.blocks.val[active.val]? = some { row with instrs := body } := by
      rw [updated, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atRow).1]
    obtain ⟨final, cur, atFinal, contents⟩ := ih (by rw [fields]; exact atBlock) here
    refine ⟨final, cur, atFinal, ?_⟩
    rw [contents, appended, List.append_assoc]
    rfl

/-- The sequence of real emits and writes determines the final active row. -/
theorem Emission.row {input : LiftInput} {index : Usize} {after : FnLift} {op : Instruction}
    (emission : Emission input index after op) {active : U32} {start : ssa.SsaBlock}
    (atBlock : emission.allocated.cur = some active)
    (atRow : emission.allocated.blocks.val[active.val]? = some start) :
    ∃ result : ssa.SsaBlock, after.cur = some active ∧ after.blocks.val[active.val]? = some result ∧
      result.instrs.val = start.instrs.val ++ op.emitted := by
  obtain ⟨result, cur, row, contents⟩ := emission.emits.row atBlock atRow
  obtain ⟨curEq, blocksEq⟩ := emission.writes.code
  exact ⟨result, curEq.trans cur, by rwa [blocksEq], contents⟩

def DataOpcode (opcode : U16) : Prop :=
  opcode = 69#u16 ∨ opcode = 164#u16 ∨ opcode = 66#u16 ∨
    (∃ head : Bool, opcode = if head then 162#u16 else 163#u16) ∨
    opcode = 65#u16 ∨ opcode = 169#u16

/-- The real dispatcher supplies the exact data instruction sequence, followed
by its BEAM register writes, for each of the seven opcode variants. -/
theorem dispatch_emission {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (family : DataOpcode ins.opcode)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ actual : Instruction, ins.opcode = actual.opcode ∧ skip = 0#usize ∧
      Nonempty (Emission input index after actual) := by
  rcases family with opcode | opcode | opcode | ⟨head, opcode⟩ | opcode | opcode
  · obtain ⟨_, _, _, _, _, first, second, dst, allocated, written, _, _, _, _, _, _,
      emitted, put, width⟩ := LiftLiteral.cons_lift_parts found opcode run
    exact ⟨.cons first second dst, opcode, width, ⟨⟨allocated, written,
      .next emitted (.done _), .next put (.done _)⟩⟩⟩
  · obtain ⟨_, _, _, args, _, dst, allocated, instr, written, _, _, _, _, _, built, emitted, put, width⟩ :=
      LiftLiteral.tuple_lift_parts found opcode run
    change ok (.MakeTuple dst args false) = ok instr at built
    obtain rfl := (Result.ok_injective built).symm
    exact ⟨.tuple args dst, opcode, width, ⟨⟨allocated, written,
      .next emitted (.done _), .next put (.done _)⟩⟩⟩
  · obtain ⟨_, _, _, _, src, dst, allocated, written, offset, _, _, _, _, _, _, emitted, put, width⟩ :=
      LiftLiteral.tuple_projection_parts found opcode run
    exact ⟨.tupleElement src (UScalar.cast .U32 offset) dst, opcode, width, ⟨⟨allocated, written,
      .next emitted (.done _), .next put (.done _)⟩⟩⟩
  · obtain ⟨_, _, _, src, dst, allocated, written, _, _, _, _, emitted, put, width⟩ :=
      LiftLiteral.cons_projection_parts (head := head) found opcode run
    exact ⟨.consElement head src dst, opcode, width, ⟨⟨allocated, written,
      .next emitted (.done _), .next put (.done _)⟩⟩⟩
  · obtain ⟨_, _, _, _, src, head, tail, _, allocated, _, written, _, _, _, _, _, _, _, emitHead, emitTail,
      writeHead, writeTail, width⟩ := LiftLiteral.get_list_parts found opcode run
    exact ⟨.splitCons src head tail, opcode, width, ⟨⟨allocated, written,
      .next emitHead (.next emitTail (.done _)), .next writeHead (.next writeTail (.done _))⟩⟩⟩
  · obtain ⟨left, right, readState, _, _, _, writeLeft, writeRight, width⟩ :=
      LiftLiteral.swap_lift_parts found opcode run
    exact ⟨.swap left right, opcode, width, ⟨⟨readState, readState, .done _,
      .next writeLeft (.next writeRight (.done _))⟩⟩⟩

/-- Match the instructions after operand materialization. No decision about
runtime values is used when calculating the linked instruction sequence. -/
def Instruction.inputs : Instruction → List ssa.ValId
  | .cons head tail _ => [head, tail]
  | .tuple args _ => args.val
  | .tupleElement src .. | .consElement _ src _ | .splitCons src .. => [src]
  | .swap left right => [left, right]

def Instruction.source (op : Instruction) (args : List FullBeam.Src) (writes : List Nat) :
    LiftGuard.SourceInstruction :=
  match op with
  | .cons .. => .data ⟨.makeCons, args, writes⟩
  | .tuple .. => .reference (.exec .makeTuple args writes)
  | .tupleElement _ field _ => .reference (.exec (.tupleGet field.val) args writes)
  | .consElement head .. => .reference (.exec (if head then .consHead else .consTail) args writes)
  | .splitCons .. => .data ⟨.splitCons, args, writes⟩
  | .swap .. => .data ⟨.swap, args, writes⟩

/-- Success cases of the source operations. Aliasing is handled by
the machines' ordered destination writes, after reading every source. -/
inductive Values : Instruction → List FullVal → List FullVal → Prop
  | cons (head tail : FullVal) {h t dst} : Values (.cons h t dst) [head, tail] [.cons head tail]
  | tuple (fields : List FullVal) {ids dst} : Values (.tuple ids dst) fields [.tuple fields]
  | tupleElement {fields : List FullVal} {value : FullVal} {src field dst} :
      fields[field.val]? = some value → Values (.tupleElement src field dst) [.tuple fields] [value]
  | consElement (head : Bool) (first rest : FullVal) {src dst} :
      Values (.consElement head src dst) [.cons first rest] [if head then first else rest]
  | splitCons (head tail : FullVal) {src h t} : Values (.splitCons src h t) [.cons head tail] [head, tail]
  | swap (left right : FullVal) {l r} : Values (.swap l r) [left, right] [right, left]

theorem Values.source_step {op : Instruction} {values results : List FullVal}
    (outcome : Values op values results) {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {args : List FullBeam.Src} {writes : List Nat} {regs : RegFile}
    (fetched : source.fetch s.frame.point = some (op.source args writes))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (written : s.frame.regs.writeMany writes results = some regs) :
    LiftGuard.sourceStep runtime source s = .next [] (s.advance.withRegs regs) := by
  cases outcome with
  | cons | splitCons | swap =>
    rw [LiftGuard.source_fetch_data runtime source s fetched]
    simp [LiftGuard.SourceData.step, LiftGuard.SourceDataOp.eval, read, written]
  | tuple =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp [FullBeam.exec, Prim.eval, read, written]
    rfl
  | tupleElement selected =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp [FullBeam.exec, Prim.eval, read, selected, written]
    rfl
  | consElement head =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    cases head <;> simp only [Bool.false_eq_true, ite_false, ite_true] at written <;>
      simp [FullBeam.exec, Prim.eval, read, written] <;> rfl

private def primitive (op : Prim) (entry : List ssa.ValId)
    (args : List ssa.ValId) (dst : ssa.ValId) : LiftSsaExt.Block :=
  .reference (.prim ⟨op, args.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩)

/-- Projection of the real emitted instructions through either linker. -/
def Instruction.blocks (entry : List ssa.ValId) : Instruction → List LiftSsaExt.Block
  | .cons head tail dst =>
    [.primitive .makeCons ([head, tail].map (CoreToFullSsa.operand entry)) [CoreToFullSsa.slot entry dst] none]
  | .tuple args dst => [primitive .makeTuple entry args.val dst]
  | .tupleElement src field dst => [primitive (.tupleGet field.val) entry [src] dst]
  | .consElement head src dst => [primitive (if head then .consHead else .consTail) entry [src] dst]
  | .splitCons src head tail =>
    [primitive .consHead entry [src] head, primitive .consTail entry [src] tail]
  | .swap .. => []

theorem Instruction.emitted_no_edge (op : Instruction) {i : Nat} {ins : ssa.SsaInstr}
    (selected : op.emitted[i]? = some ins) : ssa.verify.instr_edge ins = ok none := by
  have member := List.mem_of_getElem? selected
  cases op with
  | consElement head =>
    cases head <;> (simp [Instruction.emitted] at member; subst ins; rfl)
  | splitCons =>
    simp only [Instruction.emitted, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  | swap => simp [Instruction.emitted] at member
  | cons | tuple | tupleElement =>
    simp [Instruction.emitted] at member
    subst ins
    rfl

theorem Instruction.blocks_length (entry : List ssa.ValId) (op : Instruction) :
    (op.blocks entry).length = op.emitted.length := by cases op <;> rfl

theorem Instruction.lowered_block (op : Instruction) {program : LiftSsaExt.Program}
    {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base n : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {ins : ssa.SsaInstr} {body : LiftSsaExt.Block}
    (selected : op.emitted[n]? = some ins)
    (lowered : program.lowerInstr names f base entry ins link = some body) :
    (op.blocks entry)[n]? = some body := by
  cases op with
  | cons hd tl dst =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj selected
      cases program with
      | reference =>
        change none = some body at lowered
        contradiction
      | extended =>
        exact lowered
    | succ n => simp [Instruction.emitted] at selected
  | tuple args dst =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj selected
      rw [LiftSsaExt.Program.lower_reference (target := program) (body :=
        .prim ⟨.makeTuple, args.val.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩)
        rfl rfl] at lowered
      exact lowered
    | succ n => simp [Instruction.emitted] at selected
  | tupleElement src field dst =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj selected
      rw [LiftSsaExt.Program.lower_reference (target := program) (body :=
        .prim ⟨.tupleGet field.val, [CoreToFullSsa.operand entry src], [CoreToFullSsa.slot entry dst], none⟩)
        rfl rfl] at lowered
      exact lowered
    | succ n => simp [Instruction.emitted] at selected
  | consElement head src dst =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj selected
      cases head <;>
        rw [LiftSsaExt.Program.lower_reference (target := program) rfl rfl] at lowered <;> exact lowered
    | succ n => simp [Instruction.emitted] at selected
  | splitCons src head tail =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj selected
      rw [LiftSsaExt.Program.lower_reference (target := program) rfl rfl] at lowered
      exact lowered
    | succ n =>
      cases n with
      | zero =>
        obtain rfl := Option.some.inj selected
        rw [LiftSsaExt.Program.lower_reference (target := program) rfl rfl] at lowered
        exact lowered
      | succ n => simp [Instruction.emitted] at selected
  | swap => simp [Instruction.emitted] at selected

/-- Split-list uses the same SSA input on both projection instructions.
Its first result must have a distinct linked slot from that input. -/
def Instruction.readSlotStable (op : Instruction) (entry : List ssa.ValId) : Prop :=
  match op with
  | .splitCons src head _ => CoreToFullSsa.slot entry head ≠ CoreToFullSsa.slot entry src
  | _ => True

def Instruction.targetWrites (entry : List ssa.ValId) : Instruction → List Nat
  | .cons _ _ dst | .tuple _ dst | .tupleElement _ _ dst | .consElement _ _ dst =>
    [CoreToFullSsa.slot entry dst]
  | .splitCons _ head tail => [CoreToFullSsa.slot entry head, CoreToFullSsa.slot entry tail]
  | .swap .. => []

def Instruction.writeTarget (entry : List ssa.ValId) (op : Instruction) (regs : RegFile)
    (results : List FullVal) : Option RegFile :=
  match op with
  | .swap .. => some regs
  | _ => FullSsa.bindResults regs (op.targetWrites entry) results

def Instruction.targetRegisters (entry : List ssa.ValId) (op : Instruction) (regs : RegFile)
    (results : List FullVal) : RegFile :=
  ((op.targetWrites entry).zip results).foldl (fun vector (slot, value) => vector.write slot value) regs

theorem Values.target_write {op : Instruction} {values results : List FullVal}
    (outcome : Values op values results) (entry : List ssa.ValId) (regs : RegFile) :
    op.writeTarget entry regs results = some (op.targetRegisters entry regs results) := by
  cases outcome <;> rfl

/-- Execute the projected data instructions at their linked PCs. SWAP
changes only the compiler's register names and therefore has an empty trace. -/
theorem Values.target_steps {op : Instruction} {values results : List FullVal}
    (outcome : Values op values results) {runtime : Runtime World} {target : LiftSsaExt.Program}
    {t : State World} {entry : List ssa.ValId} {regs : RegFile}
    (fetched : ∀ i body, (op.blocks entry)[i]? = some body →
      target.fetch ⟨t.currentModule, t.frame.point.pc + i⟩ = some body)
    (read : (op.inputs.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (stable : op.readSlotStable entry)
    (written : op.writeTarget entry t.frame.regs results = some regs) :
    Steps (LiftSsaExt.step runtime target) t []
      ((t.atPc (t.frame.point.pc + op.emitted.length)).withRegs regs) := by
  have point : (⟨t.currentModule, t.frame.point.pc⟩ : Point) = t.frame.point := by cases t; rfl
  cases outcome with
  | cons hd tl =>
    have at0 := fetched 0 _ rfl
    have ran := LiftSsaExt.primitive_success_step (runtime := runtime) (by simpa only [Nat.add_zero, point, Instruction.inputs, Instruction.targetWrites, primitive] using at0)
      (.extended .makeCons _ _ none) read rfl written
    exact .next ran (.refl _)
  | tuple fields =>
    have at0 := fetched 0 _ rfl
    have ran := LiftSsaExt.primitive_success_step (runtime := runtime) (by simpa only [Nat.add_zero, point, Instruction.inputs, Instruction.targetWrites, primitive] using at0)
      (.reference .makeTuple _ _ none) read rfl written
    exact .next ran (.refl _)
  | tupleElement selected =>
    have at0 := fetched 0 _ rfl
    have ran := LiftSsaExt.primitive_success_step (runtime := runtime) (by simpa only [Nat.add_zero, point, Instruction.inputs, Instruction.targetWrites, primitive] using at0)
      (.reference (.tupleGet _) _ _ none) read (by simp [LiftSsaExt.Primitive.eval, Prim.eval, selected]) written
    exact .next ran (.refl _)
  | consElement head =>
    cases head <;>
      have at0 := fetched 0 _ rfl <;>
      have ran := LiftSsaExt.primitive_success_step (runtime := runtime) (by simpa only [Nat.add_zero, point, Instruction.inputs, Instruction.targetWrites, primitive] using at0)
        (.reference _ _ _ none) read rfl written <;>
      exact .next ran (.refl _)
  | @splitCons hd tl src head tail =>
    have at0 := fetched 0 _ rfl
    let first := t.frame.regs.write (CoreToFullSsa.slot entry head) hd
    let t1 := t.advance.withRegs first
    have headStep : LiftSsaExt.step runtime target t = .next [] t1 :=
      LiftSsaExt.primitive_success_step (by simpa only [Nat.add_zero, point, Instruction.inputs, Instruction.targetWrites, primitive] using at0) (.reference .consHead _ _ none) read rfl rfl
    have at1 := fetched 1 _ rfl
    have readSrc : t.frame.regs (CoreToFullSsa.slot entry src) = some (.cons hd tl) := by
      cases h : t.frame.regs (CoreToFullSsa.slot entry src) <;>
        simp [Instruction.inputs, CoreToFullSsa.operand, FullSsa.Operand.read, h] at read ⊢
      exact read
    have readTail : ([CoreToFullSsa.operand entry src]).mapM (FullSsa.Operand.read t1.frame.regs) =
        some [.cons hd tl] := by
      simp [t1, first, CoreToFullSsa.operand, FullSsa.Operand.read, State.withRegs, RegFile.write,
        show CoreToFullSsa.slot entry head ≠ CoreToFullSsa.slot entry src from stable, readSrc]
    have tailWrite : FullSsa.bindResults t1.frame.regs [CoreToFullSsa.slot entry tail] [tl] = some regs :=
      written
    have tailStep : LiftSsaExt.step runtime target t1 = .next [] (t1.advance.withRegs regs) :=
      LiftSsaExt.primitive_success_step (by exact at1) (.reference .consTail _ _ none) readTail rfl tailWrite
    have finish : t1.advance.withRegs regs = (t.atPc (t.frame.point.pc + 2)).withRegs regs := by
      cases t
      rfl
    exact .next headStep (.next (finish ▸ tailStep) (.refl _))
  | swap =>
    obtain rfl := (Option.some.inj written).symm
    have unchanged : (t.atPc (t.frame.point.pc + 0)).withRegs t.frame.regs = t := by cases t; rfl
    simpa only [Instruction.emitted, List.length_nil, unchanged] using
      (Steps.refl (step := LiftSsaExt.step runtime target) t)

end BeamcProofs.Sim.BeamToSsa.LiftData
