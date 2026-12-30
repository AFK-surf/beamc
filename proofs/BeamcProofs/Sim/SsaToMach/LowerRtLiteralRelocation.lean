import BeamcProofs.Sim.SsaToMach.LowerRtLiteralEntry
import BeamcProofs.Sim.SsaToMach.LowerRtLiteralWriteback

namespace BeamcProofs.Sim.SsaToMach.LowerRtLiteralRelocation

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.FullPassSound
open LowerRtLiteralEntry (linked_literal_translation)
open LowerRtLiteralPlan (MoveFlags)
open LowerRtLiteralWriteback (literalFilter apply_moves_erased_layout)
open LowerRtReductionLink (ExternalOutside replacement_at stripEdit omitted_instruction compact_eq_of_layout)

abbrev keepAt {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (flags : List Bool) (atSlot : p.functions.val[slot.val]? = some f) : Nat → Nat → Bool :=
  let edit := stripEdit (literalFilter flags) atSlot
  edit.keepPc edit.referenceBase

/-- Both layouts produced by the real writer compact to one linked program.
This gives a PC map on each side and the corresponding map on saved frames. -/
theorem apply_moves_compact {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    {moves : Slice BeamcCore.LowerRt.LiteralPlacementModel.Move} {flags : Slice Bool}
    (marked : MoveFlags moves.val flags.val)
    (written : BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves f moves flags = ok output)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot output) external = some target) :
    LowerRtReductionTrace.compact (keepAt flags.val (replacement_at atSlot output)) target =
      LowerRtReductionTrace.compact (keepAt flags.val atSlot) source :=
  compact_eq_of_layout (literalFilter flags.val) atSlot (apply_moves_erased_layout marked written)
    outside before after

def paramsAtEntry (f : ssa.SsaFunction) : List ssa.ValId :=
  (f.blocks.val.head?.map (fun row => row.params.val)).getD []

/-- A PC omitted by the literal layout executes one actual linked constant
write. The process and caller stack are preserved, and it emits no event. -/
theorem omitted_literal_step {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    {external : Exports} {program : FullSsa.Program}
    (linked : CoreToFullSsa.program (funIndex := none) p external = some program)
    {flags : List Bool} {state : FullMachine.State World}
    (runtime : Runtime World) (omitted : keepAt flags atSlot state.currentModule state.frame.point.pc = false) :
    ∃ (dst : ssa.ValId) (lit : U32) (value : FullVal),
      flags[dst.val]? = some true ∧
      (CoreToFullSsa.programLink (funIndex := none) p).literal lit.val = some value ∧
      FullSsa.step runtime program state =
        .next [] (state.advance.withRegs (state.frame.regs.write (CoreToFullSsa.slot (paramsAtEntry f) dst) value)) := by
  obtain ⟨_, code, instr, _, read, lowered, dropped, link⟩ :=
    omitted_instruction (literalFilter flags) atSlot linked omitted
  cases instr <;> try contradiction
  case ConstLiteral dst lit =>
    obtain ⟨value, litAt, rfl⟩ := linked_literal_translation lowered
    have flag : flags[dst.val]? = some true := by
      cases found : flags[dst.val]? with
      | none => simp [literalFilter, LowerRtLiteralWriteback.retainInstruction, found] at dropped
      | some flag =>
        cases flag <;> simp [literalFilter, LowerRtLiteralWriteback.retainInstruction, found] at dropped ⊢
    refine ⟨dst, lit, value, flag, link ▸ litAt, ?_⟩
    rw [FullSsa.step, read, paramsAtEntry, code.entryRead]
    rfl


open Opt.FullPassSound.Gvn
open CoreToFullSsa (blockPc)

/-- A reachable activation at an interior point of a block has executed
the earlier literal write in the same traversal of that block. Other rows
that write the value must materialize the same literal. -/
theorem literal_at_later_column {runtime : Runtime World} {program : FullSsa.Program}
    {f : ssa.SsaFunction} {base row index : Nat} {block : ssa.SsaBlock}
    {dst : ssa.ValId} {lit : U32} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : FullMachine.State World} {value : FullVal}
    (code : ReferenceFunctionCode program f base)
    (rowAt : f.blocks.val[row]? = some block)
    (literalAt : block.instrs.val[index]? = some (.ConstLiteral dst lit))
    (sameWrites : ∀ instruction ∈ block.instrs.val, dst ∈ verifierDestinations instruction →
      instruction = .ConstLiteral dst lit)
    (resolved : code.link.literal lit.val = some value)
    (reached : ReferenceRun code.cfg runtime program process args callers state)
    (past : blockPc f base row + index < state.frame.point.pc)
    (within : state.frame.point.pc ≤ blockPc f base row + block.instrs.val.length) :
    state.frame.regs (CoreToFullSsa.slot code.entry.params.val dst) = some value := by
  have baseBound : base ≤ blockPc f base row := by
    by_cases zero : row = 0
    · simp [blockPc, zero]
    · exact (CoreToFullSsa.blockPc_pos (Nat.pos_of_ne_zero zero)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp rowAt).1)).le
  induction reached with
  | entry =>
    change blockPc f base row + index < base at past
    omega
  | @take previous next writes reached transfer edge ih =>
    let column := next.frame.point.pc - (blockPc f base row + 1)
    have isNext : next.frame.point.pc = blockPc f base row + (column + 1) := by
      dsimp only [column]
      omega
    have valid : column < block.instrs.val.length := by omega
    have earlier := code.instruction_predecessor rowAt valid (reached.functionRun.inFunction code.closed)
      (isNext ▸ edge)
    obtain ⟨actual, read, translated⟩ :=
      code.instruction_at rowAt (List.getElem?_eq_getElem valid)
    have atSource : (program.blocks previous.currentModule)[previous.frame.point.pc]? = some actual := by
      rw [reached.functionRun.inModule, earlier]
      exact read
    have successor : (next.frame.point.pc, writes) ∈ referenceSuccessors previous.frame.point.pc actual := by
      change (next.frame.point.pc, writes) ∈
        (FunctionCfg.ofProgram program f.mod_atom.val base (base + code.compiled.size) []).successors
          previous.frame.point.pc at edge
      have atModule : (program.blocks f.mod_atom.val)[previous.frame.point.pc]? = some actual := by
        have moduleAt : previous.currentModule = f.mod_atom.val := reached.functionRun.inModule
        rwa [moduleAt] at atSource
      simp only [FunctionCfg.ofProgram, atModule] at edge
      cases actual <;> exact edge
    have writeValue (same : block.instrs.val[column] = .ConstLiteral dst lit) :
        next.frame.regs (CoreToFullSsa.slot code.entry.params.val dst) = some value := by
      rw [same] at translated
      obtain ⟨literal, loaded, rfl⟩ := linked_literal_translation translated
      have sameValue := Option.some.inj (resolved.symm.trans loaded)
      subst literal
      obtain ⟨trace, _, localStep⟩ := transfer.primitive atSource
      have takes := (scopedStep_next.mp localStep).1
      rw [FullSsa.step, atSource] at takes
      change TracedStep.next [] (previous.advance.withRegs
        (previous.frame.regs.write (CoreToFullSsa.slot code.entry.params.val dst) value)) =
        .next trace next at takes
      cases takes
      simp [FullMachine.State.withRegs, RegFile.write]
    by_cases first : column = index
    · apply writeValue
      simpa only [first] using (List.getElem?_eq_some_iff.mp literalAt).2
    · by_cases rewritten : CoreToFullSsa.slot code.entry.params.val dst ∈ writes
      · obtain ⟨_, definitions⟩ | ⟨_, _, _, _, empty, _⟩ := lowered_instruction_transfer translated successor
        · rw [definitions] at rewritten
          obtain ⟨defn, included, same⟩ := List.mem_map.mp rewritten
          have equality := CoreToFullSsa.slot_injective code.entry.params.val same
          subst defn
          exact writeValue (sameWrites _ (List.getElem_mem valid) included)
        · simp [empty] at rewritten
      · rw [transfer.registers.registers.unchanged _ rewritten]
        apply ih
        · omega
        · omega


open BeamcCore.LowerRt.LiteralPlacementModel (Move)
open BeamcProofs.Ssa (add1_ok bind_eq_ok sidx_ok)

private theorem push_all_rows {initial output : alloc.vec.Vec ssa.ValId}
    {uses : Slice ssa.ValId}
    (run : BeamcCore.Opt.lower_rt.push_all initial uses = ok output) :
    output.val = initial.val ++ uses.val := by
  unfold BeamcCore.Opt.lower_rt.push_all BeamcCore.Opt.lower_rt.push_all_loop at run
  refine Opt.Extracted.loop_partial _
    (fun (out, i) => out.val = initial.val ++ uses.val.take i.val)
    (fun out => out.val = initial.val ++ uses.val) ?_
    _ (by simp) _ run
  rintro ⟨out, i⟩ written
  constructor
  · intro final stopped
    simp only [BeamcCore.Opt.lower_rt.push_all_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      cases Result.ok_injective stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      have bound : uses.val.length ≤ i.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using exhausted
      simpa only [List.take_of_length_le bound] using written
  · rintro ⟨next, j⟩ advanced
    simp only [BeamcCore.Opt.lower_rt.push_all_loop.body] at advanced
    split at advanced
    · obtain ⟨item, lookedUp, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨appended, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨following, inc, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨within, equal⟩ := sidx_ok _ _ _ lookedUp
      change next.val = initial.val ++ uses.val.take j.val
      rw [add1_ok _ _ inc, List.take_succ_eq_append_getElem within, ← equal,
        BeamcProofs.Ssa.push_ok _ _ _ pushed, written, List.append_assoc]
    · cases Result.ok_injective advanced

private theorem lower_rt_instruction_reads {instr : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId}
    (run : BeamcCore.Opt.lower_rt.instr_uses instr (alloc.vec.Vec.new _) = ok uses) :
    uses.val = verifierInstructionUses instr := by
  cases instr <;> simp only [verifierInstructionUses, BeamcCore.Opt.lower_rt.instr_uses] at run ⊢
  case' RecvWait timeout _ => cases timeout
  all_goals
    repeat' first
      | rw [bind_eq_ok] at run
        obtain ⟨_, more, run⟩ := run
        replace more := BeamcProofs.Ssa.push_ok _ _ _ more
  all_goals
    first
    | replace run := BeamcProofs.Ssa.push_ok _ _ _ run
    | replace run := push_all_rows run
    | cases Result.ok_injective run
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      alloc.vec.Vec.deref, Slice.from_val, List.nil_append, List.cons_append, Option.toList]

private theorem lower_rt_terminator_reads {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link}
    {term : ssa.SsaTerm} {actual : FullSsa.Term} {uses : alloc.vec.Vec ssa.ValId}
    (lowered : CoreToFullSsa.term f base entry resolve term link = some actual)
    (run : BeamcCore.Opt.lower_rt.term_uses term (alloc.vec.Vec.new _) = ok uses) :
    uses.val = verifierTerminatorUses term := by
  cases term
  case Switch => cases lowered
  all_goals simp only [verifierTerminatorUses, BeamcCore.Opt.lower_rt.term_uses] at run ⊢
  all_goals
    repeat' first
      | rw [bind_eq_ok] at run
        obtain ⟨_, more, run⟩ := run
        first
        | replace more := BeamcProofs.Ssa.push_ok _ _ _ more
        | replace more := push_all_rows more
  all_goals
    first
    | replace run := BeamcProofs.Ssa.push_ok _ _ _ run
    | replace run := push_all_rows run
    | cases Result.ok_injective run
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val,
      alloc.vec.Vec.from, alloc.vec.Vec.deref, Slice.from_val, List.nil_append, List.cons_append]

private theorem target_writes_same_literal {input output : ssa.SsaFunction}
    {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool} {m : Move}
    (large : BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool input = ok true)
    (planned : BeamcCore.LowerRt.lower_rt.literal_placement.plan input = ok (moves, flags))
    (applied : BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves input moves.deref flags.deref = ok output)
    (unique : (input.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (move : m ∈ moves.val) {row : Nat} {block : ssa.SsaBlock}
    (inTarget : output.blocks.val[row]? = some block)
    {instruction : ssa.SsaInstr} (inBlock : instruction ∈ block.instrs.val)
    (defined : m.2.2.1 ∈ verifierDestinations instruction) :
    instruction = .ConstLiteral m.2.2.1 m.2.2.2 := by
  obtain ⟨_, _, origins, _, _⟩ := LowerRtLiteralPlan.plan_moves large planned
  obtain ⟨origin, body, fromAt, wasLiteral, _, _⟩ := origins m move
  obtain ⟨column, read⟩ := List.mem_iff_getElem?.mp wasLiteral
  have firstDefines : m.2.2.1 ∈ verifierDestinations (.ConstLiteral m.2.2.1 m.2.2.2) := by
    simp [verifierDestinations]
  have equal_writer {i : Nat} {b : ssa.SsaBlock} (located : input.blocks.val[i]? = some b)
      (contained : instruction ∈ b.instrs.val) : instruction = .ConstLiteral m.2.2.1 m.2.2.2 := by
    obtain ⟨position, before⟩ := List.mem_iff_getElem?.mp contained
    obtain ⟨sameRow, sameColumn⟩ :=
      unique_instruction_destination unique fromAt located read before firstDefines defined
    subst i position
    cases Option.some.inj (located.symm.trans fromAt)
    exact Option.some.inj (before.symm.trans read)
  obtain ⟨original, originalAt, written⟩ := LowerRtLiteralWriteback.apply_moves_origin applied inTarget
  rcases written instruction inBlock with carried | ⟨inserted, scheduled, emits⟩
  · exact equal_writer originalAt carried
  · obtain ⟨origin', body', fromAt', literal, _, _⟩ := origins inserted (by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using scheduled)
    exact equal_writer fromAt' (emits.symm ▸ literal)


private theorem filtered_at {α : Type} {keep : α → Bool} {rows : List α} {i : Nat} {a : α}
    (read : rows[i]? = some a) (kept : keep a = true) :
    (rows.filter keep)[((rows.take i).filter keep).length]? = some a := by
  obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp read
  have split : rows = rows.take i ++ a :: rows.drop (i + 1) := calc
    rows = rows.take i ++ rows.drop i := (List.take_append_drop i rows).symm
    _ = _ := by rw [List.drop_eq_getElem_cons inside, equal]
  conv_lhs => arg 1; rw [split, List.filter_append]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  simp [kept]

private theorem filtered_from {α : Type} {keep : α → Bool} {rows : List α} {k : Nat} {a : α}
    (read : (rows.filter keep)[k]? = some a) :
    ∃ i, rows[i]? = some a ∧ ((rows.take i).filter keep).length = k := by
  induction rows generalizing k with
  | nil => simp at read
  | cons head tail ih =>
    cases kept : keep head
    · simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false] at read
      obtain ⟨i, atOriginal, before⟩ := ih read
      exact ⟨i + 1, atOriginal, by simpa [kept] using before⟩
    · simp only [List.filter_cons, kept, ite_true] at read
      cases k with
      | zero => exact ⟨0, read, rfl⟩
      | succ k =>
        obtain ⟨i, atOriginal, before⟩ := ih read
        refine ⟨i + 1, atOriginal, ?_⟩
        simp [kept, before]

private theorem filtered_prefix_len_mono {α : Type} (keep : α → Bool) (rows : List α)
    {i j : Nat} (ordered : i ≤ j) :
    ((rows.take i).filter keep).length ≤ ((rows.take j).filter keep).length := by
  have part : List.Sublist (rows.take i) (rows.take j) := by
    simpa only [List.take_take, Nat.min_eq_left ordered] using List.take_sublist i (rows.take j)
  exact (part.filter keep).length_le

private theorem retained_after_literal {flags : List Bool} {rows before after : List ssa.SsaInstr}
    {m : Move} {i : Nat} {op : ssa.SsaInstr}
    (written : rows = before ++ LowerRtLiteralWriteback.moveInstruction m :: after)
    (bit : flags[m.2.2.1.val]? = some true)
    (read : rows[i]? = some op)
    (kept : LowerRtLiteralWriteback.retainInstruction flags op = true)
    (prefixLength : (before.filter (LowerRtLiteralWriteback.retainInstruction flags)).length ≤
      ((rows.take i).filter (LowerRtLiteralWriteback.retainInstruction flags)).length) :
    before.length < i := by
  have prior : rows.take before.length = before := by
    rw [written, List.take_append_length]
  have inserted : rows[before.length]? = some (LowerRtLiteralWriteback.moveInstruction m) := by
    rw [written, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  by_contra! notAfter
  rcases Nat.lt_or_eq_of_le notAfter with earlier | same
  · have lift := filtered_prefix_len_mono (LowerRtLiteralWriteback.retainInstruction flags) rows earlier
    rw [prior, List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp read).1,
      (List.getElem?_eq_some_iff.mp read).2, List.filter_append] at lift
    simp only [List.filter_cons, kept, ite_true, List.filter_nil, List.length_append, List.length_cons,
      List.length_nil] at lift
    omega
  · rw [same, inserted] at read
    cases Option.some.inj read
    simp [LowerRtLiteralWriteback.moveInstruction, LowerRtLiteralWriteback.retainInstruction, bit] at kept

/-- In the relocated function, every actual read of a planned literal slot
occurs after the inserted write in the same traversal of the destination
block. The original verifier supplies uniqueness of the literal definition. -/
theorem placed_literal_at_linked_read {runtime : Runtime World} {program : FullSsa.Program}
    {input output : ssa.SsaFunction} {base : Nat} {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    {m : Move} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : FullMachine.State World} {actual : FullSsa.Block}
    (code : ReferenceFunctionCode program output base)
    (accepted : ssa.verify.verify_code input = ok 0#u8)
    (fits : instructionCount input.blocks.val < 2 ^ 32)
    (large : BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool input = ok true)
    (planned : BeamcCore.LowerRt.lower_rt.literal_placement.plan input = ok (moves, flags))
    (applied : BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves input moves.deref flags.deref = ok output)
    (chosen : m ∈ moves.val)
    (reached : ReachableReferenceRun code.cfg runtime program process args callers state)
    (atUse : (program.blocks state.currentModule)[state.frame.point.pc]? = some actual)
    (used : CoreToFullSsa.operand code.entry.params.val m.2.2.1 ∈ Compaction.blockOperands actual) :
    ∃ value, code.link.literal m.2.2.2.val = some value ∧
      (CoreToFullSsa.operand code.entry.params.val m.2.2.1).read state.frame.regs = some value := by
  obtain ⟨_, scans, origins, bitmap, _⟩ := LowerRtLiteralPlan.plan_moves large planned
  have marked := (bitmap _).mpr ⟨m, chosen, rfl⟩
  obtain ⟨_, _, _, _, recorded, _⟩ := origins m chosen
  obtain ⟨original, target, prior, tail, oldAt, targetAt, stored, priorErased⟩ :=
    LowerRtLiteralWriteback.apply_moves_insert large planned applied chosen
  let kept := LowerRtLiteralWriteback.retainInstruction flags.val
  let sourceLayout := LowerRtLiteralWriteback.literalFilter flags.val
  have sliceLayout :
      output.blocks.val.map sourceLayout.block = input.blocks.val.map sourceLayout.block := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using
      (LowerRtLiteralWriteback.apply_moves_erased_layout
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using bitmap) applied).2
  have history := reached.run
  rw [history.functionRun.inModule] at atUse
  obtain ⟨there, read, location⟩ :=
    code.instruction_location (history.functionRun.inFunction code.closed)
  have sameInstruction := Option.some.inj (atUse.symm.trans read)
  subst there
  have slotRead : CoreToFullSsa.slot code.entry.params.val m.2.2.1 ∈
      (Compaction.blockOperands actual).flatMap operandSlots := by
    exact List.mem_flatMap.mpr ⟨_, used, by simp [CoreToFullSsa.operand, operandSlots]⟩
  have unique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits
  have atLiteral : target.instrs.val[prior.length]? = some (.ConstLiteral m.2.2.1 m.2.2.2) := by
    rw [stored, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have compareRow {row : Nat} {body : ssa.SsaBlock} (inOutput : output.blocks.val[row]? = some body) :
      ∃ orig, input.blocks.val[row]? = some orig ∧
        body.term = orig.term ∧ body.instrs.val.filter kept = orig.instrs.val.filter kept := by
    have same := congrArg (fun blocks => blocks[row]?) sliceLayout
    rw [List.getElem?_map, List.getElem?_map, inOutput, Option.map_some] at same
    cases old : input.blocks.val[row]? with
    | none => simp [old] at same
    | some orig =>
      simp only [old, Option.map_some, Option.some.injEq, LowerRtReductionLink.RowFilter.block,
        Prod.mk.injEq] at same
      exact ⟨orig, rfl, same.2.2.1, same.2.2.2⟩
  have finish (past : blockPc output base m.1.val + prior.length < state.frame.point.pc)
      (within : state.frame.point.pc ≤ blockPc output base m.1.val + target.instrs.val.length) :
      ∃ value, code.link.literal m.2.2.2.val = some value ∧
        (CoreToFullSsa.operand code.entry.params.val m.2.2.1).read state.frame.regs = some value := by
    obtain ⟨_, _, translated⟩ := code.instruction_at targetAt atLiteral
    obtain ⟨value, resolved, _⟩ := linked_literal_translation translated
    exact ⟨value, resolved, literal_at_later_column code targetAt atLiteral
      (fun _ hm defn => target_writes_same_literal large planned applied unique chosen targetAt hm defn)
      resolved history past within⟩
  cases location with
  | instruction row column body instr _ rowAt colAt pcAt lowered =>
    obtain ⟨old, before, _, filtered⟩ := compareRow rowAt
    have fetched := lowered_instruction_read_slots lowered
    rw [fetched] at slotRead
    obtain ⟨ssaArg, readOperand, atSlot⟩ := List.mem_map.mp slotRead
    cases CoreToFullSsa.slot_injective code.entry.params.val atSlot
    have retained : kept instr = true := by
      cases instr <;> try rfl
      simp [verifierInstructionUses] at readOperand
    have atFiltered := filtered_at colAt retained
    rw [filtered] at atFiltered
    obtain ⟨sourceCol, originalAt, sourcePosition⟩ := filtered_from atFiltered
    let block : Usize := UScalar.ofNatCore row (vector_index_fits (List.getElem?_eq_some_iff.mp before).1)
    have blockVal : block.val = row := UScalar.ofNatCore_val_eq ..
    have scanned := (scans block old (by rwa [blockVal])).1 sourceCol instr originalAt
    obtain ⟨actualUses, computed, covers⟩ := scanned
    have member : m.2.2.1 ∈ actualUses.val := by
      rw [lower_rt_instruction_reads computed]
      exact readOperand
    obtain ⟨sameBlock, withinCol⟩ := covers _ member _ recorded
    have sameRow : row = m.1.val := blockVal.symm.trans (congrArg UScalar.val sameBlock).symm
    rw [sameRow] at rowAt before pcAt
    cases Option.some.inj (before.symm.trans oldAt)
    cases Option.some.inj (rowAt.symm.trans targetAt)
    apply finish
    · rw [pcAt]
      apply Nat.add_lt_add_left
      apply retained_after_literal stored marked colAt retained
      rw [priorErased, ← sourcePosition]
      exact filtered_prefix_len_mono kept original.instrs.val withinCol
    · rw [pcAt]
      exact Nat.add_le_add_left (List.getElem?_eq_some_iff.mp colAt).1.le _
  | terminator row body term rowAt pcAt lowered =>
    obtain ⟨old, before, termEq, _⟩ := compareRow rowAt
    obtain ⟨ssaArg, readOperand, atSlot⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered slotRead)
    cases CoreToFullSsa.slot_injective code.entry.params.val atSlot
    let block : Usize := UScalar.ofNatCore row (vector_index_fits (List.getElem?_eq_some_iff.mp before).1)
    have blockVal : block.val = row := UScalar.ofNatCore_val_eq ..
    obtain ⟨actualUses, computed, covers⟩ := (scans block old (by rwa [blockVal])).2
    have member : m.2.2.1 ∈ actualUses.val := by
      rw [lower_rt_terminator_reads (termEq ▸ lowered) computed, ← termEq]
      exact readOperand
    obtain ⟨sameBlock, _⟩ := covers _ member _ recorded
    have sameRow : row = m.1.val := blockVal.symm.trans (congrArg UScalar.val sameBlock).symm
    rw [sameRow] at rowAt pcAt
    cases Option.some.inj (rowAt.symm.trans targetAt)
    apply finish <;> rw [pcAt]
    · exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp atLiteral).1 _

end BeamcProofs.Sim.SsaToMach.LowerRtLiteralRelocation
