import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

private theorem read_edge_arguments (regs : RegFile) (destinations : List Nat)
    (operands : List Operand) {values : List FullVal}
    (lengths : destinations.length = operands.length)
    (evaluated : operands.mapM (Operand.read regs) = some values) :
    ((destinations.zip operands).mapM fun (dst, arg) =>
      (arg.read regs).map (dst, ·)) = some (destinations.zip values) := by
  induction destinations generalizing operands values with
  | nil =>
    cases operands with
    | nil => rfl
    | cons => simp at lengths
  | cons dst rest ih =>
    cases operands with
    | nil => simp at lengths
    | cons arg args =>
      simp only [List.mapM_cons, Option.bind_eq_bind, List.zip_cons_cons] at evaluated ⊢
      cases argVal : arg.read regs with
      | none => simp [argVal] at evaluated
      | some val =>
        cases argsVal : args.mapM (Operand.read regs) with
        | none => simp [argVal, argsVal] at evaluated
        | some restValues =>
          simp only [argVal, argsVal, Option.bind_some] at evaluated
          have same : val :: restValues = values := Option.some.inj evaluated
          subst values
          have restLength : rest.length = args.length := by simpa using lengths
          simp [ih args restLength argsVal]

private theorem translated_jump_step (runtime : Runtime World) (target : Program)
    (state : State World) {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {header : ssa.SsaBlock} {base : Nat} {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {values : List FullVal} (localEntry : ssa.FuncId → Option Nat)
    (headerAt : f.blocks.val[dest.val]? = some header)
    (arity : header.params.val.length = args.val.length)
    (evaluated : (args.val.map (operand entry)).mapM (Operand.read state.frame.regs) = some values)
    (placed : (target.blocks state.currentModule)[state.frame.point.pc]? =
      (term f base entry localEntry (.Jump dest args)).map Block.control) :
    step runtime target state = jump runtime
      (state.withRegs (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) state.frame.regs))
      (blockPc f base dest.val) := by
  have zipMap (destinations sources : List ssa.ValId) :
      (destinations.zip sources).map (fun (dest, src) => (slot entry dest, operand entry src)) =
        (destinations.map (slot entry)).zip (sources.map (operand entry)) := by
    induction destinations generalizing sources with
    | nil => simp
    | cons dest rest ih =>
      cases sources with
      | nil => simp
      | cons src srcs => simp [List.zip_cons_cons, ih srcs]
  have pairMap := zipMap header.params.val args.val
  have lengths : (header.params.val.map (slot entry)).length =
      (args.val.map (operand entry)).length := by simpa using arity
  have read := read_edge_arguments state.frame.regs (header.params.val.map (slot entry))
    (args.val.map (operand entry)) lengths evaluated
  simp [step, placed, term, edge, headerAt, arity, exec, execTerm, Operand.read, pairMap]
  rw [execEdge, read]

/-- The actual Rust TCO emits a jump to the relocated header. FullSsa's edge
reads the same argument tuple before committing the parameter writes, even
when argument and destination registers overlap. This theorem describes the
jump step after any inserted reduction check has executed. -/
theorem tco_backedge_step (runtime : Runtime World) (target : Program)
    (state : State World) {p q : ssa.SsaProgram} {fi : Std.Usize}
    (output : TcoOutput p q fi) {index : Nat} {old : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId} {base : Nat} {entry : List ssa.ValId}
    {values : List FullVal} (localEntry : ssa.FuncId → Option Nat)
    (blockAt : output.relocated.blocks.val[index]? = some old)
    (selfTail : old.term = .TailCallDirect output.original.id args)
    (fits : headerFits output.relocated.blocks output.relocated.val_types output.header args = true)
    {header : ssa.SsaBlock}
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (arity : header.params.val.length = args.val.length)
    (evaluated : (args.val.map (operand entry)).mapM (Operand.read state.frame.regs) = some values)
    (placed : (target.blocks state.currentModule)[state.frame.point.pc]? =
      (output.rewritten.blocks.val[index]?.bind fun b =>
        (term output.rewritten base entry localEntry b.term).map Block.control)) :
    step runtime target state = jump runtime
      (state.withRegs (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) state.frame.regs))
      (blockPc output.rewritten base output.header.val) := by
  obtain ⟨out, rewrittenAt, jumpTerm, _⟩ := output.tail_charge blockAt selfTail fits
  exact translated_jump_step runtime target state localEntry headerAt arity evaluated
    (by simpa only [rewrittenAt, Option.bind_some, jumpTerm] using placed)

/-- The actual fresh entry forwards its ABI tuple to the relocated header
in one silent forward jump, so the trampoline does not charge reductions. -/
theorem tco_entry_step (runtime : Runtime World) (target : Program) (state : State World)
    {p q : ssa.SsaProgram} {fi : Std.Usize} (output : TcoOutput p q fi)
    {header : ssa.SsaBlock} {base : Nat} {values : List FullVal}
    (localEntry : ssa.FuncId → Option Nat)
    (bound : output.original.blocks.val.length ≤ Std.U32.max)
    (pc : state.frame.point.pc = base)
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (arity : header.params.val.length = output.params.val.length)
    (evaluated : (output.params.val.map (operand output.params.val)).mapM
      (Operand.read state.frame.regs) = some values)
    (placed : (target.blocks state.currentModule)[state.frame.point.pc]? =
      (output.rewritten.blocks.val[0]?.bind fun b =>
        (term output.rewritten base output.params.val localEntry b.term).map Block.control)) :
    step runtime target state = .next []
      ((state.withRegs (((header.params.val.map (slot output.params.val)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) state.frame.regs)).atPc
        (blockPc output.rewritten base output.header.val)) := by
  have entry := output.entry_trampoline bound
  rw [translated_jump_step runtime target state localEntry headerAt arity evaluated
    (by simpa only [entry, Option.bind_some] using placed)]
  have headerPos : 0 < output.header.val := by
    have splice := prepend_entry_layout (by simpa only [output.allocatedBlocks] using bound)
      output.relocation
    obtain ⟨_, originalEntry, _⟩ := output.guard
    have nonempty := (List.getElem?_eq_some_iff.mp originalEntry).1
    rw [splice.1, output.allocatedBlocks]
    exact nonempty
  have headerIn := (List.getElem?_eq_some_iff.mp headerAt).1
  have forward := blockPc_pos (base := base) headerPos (Nat.le_of_lt headerIn)
  simp [jump, State.withRegs, pc, Nat.not_le.mpr forward]

private theorem charge_unobservable (slice budget cost : Nat) :
    FullPassSound.eraseInternalEvents (Spec.charge slice budget cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [Spec.yieldTrace, FullPassSound.eraseInternalEvents]

/-- Both sides of a rewritten self tail call reach the corresponding entry
without any language-level event. Only the scheduler counter can differ
from the process data before either transition. -/
theorem tail_call_and_jump (runtime : Runtime World) (s t : State World)
    (sourcePc targetPc : Nat) (args : List FullVal) (regs : RegFile) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      callLocal runtime s sourcePc args .tail = .next sourceTrace sourceNext ∧
      jump runtime (t.withRegs regs) targetPc = .next targetTrace targetNext ∧
      FullPassSound.eraseInternalEvents sourceTrace = [] ∧
      FullPassSound.eraseInternalEvents targetTrace = [] ∧
      sourceNext.stack = s.stack ∧ targetNext.stack = t.stack ∧
      sourceNext.frame = ⟨⟨s.currentModule, sourcePc⟩, fun n => args[n]?, [], none⟩ ∧
      targetNext.frame = ((t.withRegs regs).atPc targetPc).frame ∧
      { sourceNext.process with reds := s.process.reds } = s.process ∧
      { targetNext.process with reds := t.process.reds } = t.process := by
  let sourceCharge := Spec.charge runtime.sliceReds s.process.reds 1
  let sourceNext : State World :=
    { frame := ⟨⟨s.currentModule, sourcePc⟩, fun n => args[n]?, [], none⟩
      stack := s.stack
      process := { s.process with reds := sourceCharge.2 } }
  have source :
      callLocal runtime s sourcePc args .tail = .next sourceCharge.1 sourceNext := by
    simp [callLocal, State.charge, enterCall, TracedStep.prepend, sourceNext, sourceCharge,
      State.currentModule]
  have reset (process : Process World) (reds : Nat) :
      { { process with reds } with reds := process.reds } = process := by
    cases process
    rfl
  by_cases back : targetPc ≤ t.frame.point.pc
  · let targetCharge := Spec.charge runtime.sliceReds t.process.reds 1
    let targetNext := { ((t.withRegs regs).atPc targetPc) with
      process := { t.process with reds := targetCharge.2 } }
    refine ⟨sourceCharge.1, targetCharge.1, sourceNext, targetNext, source, ?_,
      charge_unobservable _ _ _, charge_unobservable _ _ _, rfl, rfl, rfl, rfl,
      reset s.process _, reset t.process _⟩
    simp [jump, State.charge, State.withRegs, State.atPc, back, targetNext, targetCharge]
  · refine ⟨sourceCharge.1, [], sourceNext, (t.withRegs regs).atPc targetPc, source, ?_,
      charge_unobservable _ _ _, rfl, rfl, rfl, rfl, rfl,
      reset s.process _, reset t.process t.process.reds⟩
    simp [jump, State.withRegs, back]

/-- The actual rewritten tail terminator and its old direct call have the
same visible trace for any reduction budgets. The argument reads can use
different SSA slots on the two sides. -/
theorem tco_tail_steps (runtime : Runtime World) (source target : Program)
    (s t : State World) {p q : ssa.SsaProgram} {fi : Std.Usize}
    (output : TcoOutput p q fi) {index : Nat} {old header : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId} {sourceArgs : List Operand} {values : List FullVal}
    {sourcePc base : Nat} {entry : List ssa.ValId}
    (localEntry : ssa.FuncId → Option Nat)
    (sourceCode : (source.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.callDirect sourcePc sourceArgs .tail)))
    (sourceRead : sourceArgs.mapM (Operand.read s.frame.regs) = some values)
    (blockAt : output.relocated.blocks.val[index]? = some old)
    (selfTail : old.term = .TailCallDirect output.original.id args)
    (fits : headerFits output.relocated.blocks output.relocated.val_types output.header args = true)
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (arity : header.params.val.length = args.val.length)
    (targetRead : (args.val.map (operand entry)).mapM (Operand.read t.frame.regs) = some values)
    (targetCode : (target.blocks t.currentModule)[t.frame.point.pc]? =
      (output.rewritten.blocks.val[index]?.bind fun b =>
        (term output.rewritten base entry localEntry b.term).map Block.control)) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      step runtime source s = .next sourceTrace sourceNext ∧
      step runtime target t = .next targetTrace targetNext ∧
      FullPassSound.eraseInternalEvents sourceTrace =
        FullPassSound.eraseInternalEvents targetTrace ∧
      sourceNext.stack = s.stack ∧ targetNext.stack = t.stack ∧
      sourceNext.frame = ⟨⟨s.currentModule, sourcePc⟩, fun n => values[n]?, [], none⟩ ∧
      targetNext.frame = ((t.withRegs (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) t.frame.regs)).atPc
          (blockPc output.rewritten base output.header.val)).frame ∧
      { sourceNext.process with reds := s.process.reds } = s.process ∧
      { targetNext.process with reds := t.process.reds } = t.process := by
  have oldStep : step runtime source s = callLocal runtime s sourcePc values .tail := by
    simp only [step, sourceCode, exec, execTerm, sourceRead]
  rw [oldStep, tco_backedge_step runtime target t output localEntry
    blockAt selfTail fits headerAt arity targetRead targetCode]
  obtain ⟨st, tt, sn, tn, hSource, hTarget, erasedSource, erasedTarget, related⟩ :=
    tail_call_and_jump runtime s t sourcePc (blockPc output.rewritten base output.header.val)
      values (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) t.frame.regs)
  exact ⟨st, tt, sn, tn, hSource, hTarget, erasedSource.trans erasedTarget.symm, related⟩

end BeamcProofs.Opt.Extracted.CoreToFullSsa
