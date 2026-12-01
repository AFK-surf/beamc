import BeamcProofs.Opt.Extracted.InstDceFull
import BeamcProofs.Opt.Extracted.ProgramSimulation

namespace BeamcProofs.Opt.Extracted.DceSimulation

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa InstDceFull ProgramSimulation

/-- The run's marks in the register space of this translated function. -/
noncomputable def liveSlot (entry : List ssa.ValId) (live : opt.util.BitSet) (reg : Nat) : Bool := by
  classical
  exact decide (∃ id : ssa.ValId, slot entry id = reg ∧ InterfProofs.bmem live id.val = true)

@[simp] theorem liveSlot_slot (entry : List ssa.ValId) (live : opt.util.BitSet) (id : ssa.ValId) :
    liveSlot entry live (slot entry id) = InterfProofs.bmem live id.val := by
  apply Bool.eq_iff_iff.mpr
  simp only [liveSlot, decide_eq_true_eq]
  constructor
  · rintro ⟨other, same, marked⟩
    simpa only [slot_injective entry same] using marked
  · exact fun marked => ⟨id, rfl, marked⟩

/-- The reachable obligations for an omitted primitive come from its source
instruction, placement in the translated program and successful evaluation. -/
inductive RemovedPrefix (runtime : Runtime World) (source : Program)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : Link)
    (live : opt.util.BitSet) : List ssa.SsaInstr → State World → State World → Prop where
  | nil (state) : RemovedPrefix runtime source f base entry link live [] state state
  | cons {rust rest start finish body defs id args value} :
      ¬InstDce.Required f.val_types.deref live rust →
      opt.ir.instr_defs rust (alloc.vec.Vec.new ssa.ValId) = ok defs → id ∈ defs.val →
      instr f base entry rust link = some (.prim body) →
      codeAt source start = instr f base entry rust link →
      body.replacements = [slot entry id] →
      body.args.mapM (Operand.read start.frame.regs) = some args →
      body.op.eval runtime start.currentModule start.process args = .values [value] start.process [] →
      RemovedPrefix runtime source f base entry link live rest
        (start.advance.withRegs (start.frame.regs.write (slot entry id) value)) finish →
      RemovedPrefix runtime source f base entry link live (rust :: rest) start finish

theorem RemovedPrefix.execute {runtime : Runtime World} {source : Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {live : opt.util.BitSet} {rust : List ssa.SsaInstr} {start finish : State World}
    (removed : RemovedPrefix runtime source f base entry link live rust start finish)
    {regs : RegFile} (agreement : Agree (liveSlot entry live) start.frame.regs regs) :
    Steps (FullSsa.step runtime source) start [] finish ∧
      Agree (liveSlot entry live) finish.frame.regs regs ∧
      finish.frame.point.modAtom = start.frame.point.modAtom ∧
      finish.frame.point.pc = start.frame.point.pc + rust.length ∧
      finish.stack = start.stack ∧ finish.process = start.process := by
  induction removed with
  | nil state => exact ⟨.refl state, agreement, rfl, by simp, rfl, rfl⟩
  | @cons rust rest start finish body defs id args value omitted enumerated defined
      translated placed resultSlot evaluated successful _ ih =>
    have dead : liveSlot entry live (slot entry id) = false := by
      rw [liveSlot_slot]
      cases marked : InterfProofs.bmem live id.val
      · rfl
      · exact False.elim (omitted (.inr ⟨defs, id, enumerated, defined, marked⟩))
    obtain ⟨one, preserved⟩ := skipped_primitive runtime start body
      agreement dead resultSlot evaluated successful
    obtain ⟨steps, regs, modAtom, pc, stack, process⟩ := ih preserved
    refine ⟨.next (first := []) (rest := []) ?_ steps, regs, modAtom, ?_, stack, process⟩
    · unfold FullSsa.step
      change (match codeAt source start with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source start block) = _
      rw [placed, translated]
      exact one
    · change finish.frame.point.pc = (start.frame.point.pc + 1) + rest.length at pc
      simp only [List.length_cons]
      omega

private theorem omitted_row {types : Slice ssa.ValType} {live : opt.util.BitSet}
    {instructions : List ssa.SsaInstr}
    (omitted : ∀ i ∈ instructions, ¬InstDce.Required types live i) :
    InstDce.requiredInstructions types live instructions = [] := by
  induction instructions with
  | nil => rfl
  | cons i rest ih =>
    have dropped := omitted i (List.mem_cons_self ..)
    have tail := ih (fun j member => omitted j (List.mem_cons_of_mem i member))
    simpa [InstDce.requiredInstructions, dropped] using tail

/-- Relate the source instruction number to the compacted destination using
the actual Rust output row. A run of dead instructions consumes source PCs
without taking any destination PCs. -/
theorem compacted_index (f out : ssa.SsaFunction) {entry : ssa.SsaBlock}
    (entryAt : f.blocks.val[0]? = some entry) (run : opt.rewrite.dce f = ok out) :
    ∃ (live : opt.util.BitSet), ∀ (i : Nat) (old : ssa.SsaBlock),
      f.blocks.val[i]? = some old →
      ∃ row : ssa.SsaBlock, out.blocks.val[i]? = some row ∧
        ∀ (prior omitted : List ssa.SsaInstr) (ins : ssa.SsaInstr) (later : List ssa.SsaInstr),
          old.instrs.val = prior ++ omitted ++ ins :: later →
          (∀ j ∈ omitted, ¬InstDce.Required f.val_types.deref live j) →
          InstDce.Required f.val_types.deref live ins →
          row.instrs.val[(InstDce.requiredInstructions f.val_types.deref live prior).length]? =
            some ins := by
  obtain ⟨_, _, live, _, _, _, rows⟩ := InstDceLive.dce_keeps_exactly_required entryAt run
  refine ⟨live, ?_⟩
  intro i old blockAt
  obtain ⟨row, rowAt, instructions, _⟩ := rows i old blockAt
  refine ⟨row, rowAt, ?_⟩
  intro prior omitted ins later split dead kept
  have omittedEmpty := omitted_row dead
  have whole : row.instrs.val = InstDce.requiredInstructions f.val_types.deref live prior ++
      ins :: InstDce.requiredInstructions f.val_types.deref live later := by
    rw [instructions, split]
    simp only [InstDce.requiredInstructions, List.filter_append, List.filter_cons,
      decide_eq_true_eq, kept, ↓reduceIte] at omittedEmpty ⊢
    simp only [omittedEmpty, List.append_nil]
  rw [whole]
  simp

private theorem edge_frame (runtime : Runtime World) (edge : Edge) {s next : State World}
    {trace : Trace} (transition : execEdge runtime s edge = .next trace next) :
    next.frame.point = ⟨s.currentModule, edge.target⟩ ∧
    next.frame.handlers = s.frame.handlers ∧ next.frame.caught = s.frame.caught ∧
    next.stack = s.stack ∧ SameProcess next.process s.process := by
  unfold execEdge at transition
  split at transition
  · contradiction
  · by_cases charged : edge.target ≤ s.frame.point.pc
    · simp only [jump, State.charge, State.withRegs, charged, ↓reduceIte] at transition
      cases budget : Spec.charge runtime.sliceReds s.process.reds 1 with
      | mk actual reds =>
        rw [budget] at transition
        cases transition
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [jump, State.withRegs, charged, ↓reduceIte] at transition
      cases transition
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A filtered Rust jump reaches the relocated destination without changing
the saved continuations. Only the destination's live slots need agree. -/
theorem jump_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    (before after : Edge) (live : opt.util.BitSet) (entry params : List ssa.ValId)
    {args : alloc.vec.Vec ssa.ValId} {mask : Slice Bool} {destination : ssa.BlockId}
    {out : ssa.SsaTerm} {values : List (Nat × FullVal)}
    (run : opt.rewrite.filter_edge_args (.Jump destination args) opt.ir.ARM_JUMP mask = ok out)
    (arity : params.length = args.val.length)
    (maskBits : mask.val = params.map (fun id => InterfProofs.bmem live id.val))
    (bindings : before.arguments = (params.zip args.val).map
      (fun (dst, arg) => (slot entry dst, operand entry arg)))
    (filtered : ∀ kept, out = .Jump destination kept →
      after.arguments = ((params.filter (fun id => InterfProofs.bmem live id.val)).zip kept.val).map
        (fun (dst, arg) => (slot entry dst, operand entry arg)))
    (sourceCode : codeAt source s = some (.control (.condBr (.constant (.bool true)) before before)))
    (targetCode : codeAt target t = some (.control (.condBr (.constant (.bool true)) after after)))
    (sameSlots : Agree (liveSlot entry live) s.frame.regs t.frame.regs)
    (evaluated : readArguments s.frame.regs before.arguments = some values)
    (liveOperands : ∀ dst arg, (dst, arg) ∈ params.zip args.val →
      InterfProofs.bmem live dst.val = true → InterfProofs.bmem live arg.val = true)
    (landed : layout.points ⟨s.currentModule, before.target⟩ ⟨t.currentModule, after.target⟩)
    (needed : ∀ left right, layout.slots ⟨s.currentModule, before.target⟩
      ⟨t.currentModule, after.target⟩ left = some right → left = right ∧ liveSlot entry live left = true) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  obtain ⟨st, tt, sn, tn, left, right, observed, _, _, regs⟩ := rust_jump_edge_step
    runtime s t before after live (liveSlot entry live) entry params run arity maskBits
    (liveSlot_slot entry live) bindings filtered sameSlots evaluated liveOperands
  obtain ⟨sp, sh, sc, ss, sw⟩ := edge_frame runtime before left
  obtain ⟨tp, th, tc, ts, tw⟩ := edge_frame runtime after right
  have sourceStep : FullSsa.step runtime source s = .next st sn := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simpa [sourceCode, FullSsa.exec, FullSsa.execTerm, Operand.read] using left
  have targetStep : FullSsa.step runtime target t = .next tt tn := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simpa [targetCode, FullSsa.exec, FullSsa.execTerm, Operand.read] using right
  rw [targetStep]
  refine ⟨st, sn, by simpa only [List.append_nil] using Steps.next sourceStep (.refl sn), observed,
    ⟨?_, ?_, ?_⟩⟩
  · refine ⟨by simpa only [sp, tp] using landed, ?_, sh.trans related.frame.sourceHandlers,
      th.trans related.frame.targetHandlers, sc.trans related.frame.sourceCaught,
      tc.trans related.frame.targetCaught⟩
    intro a b lookup
    obtain ⟨rfl, marked⟩ := needed a b (by simpa only [sp, tp] using lookup)
    exact regs a marked
  · simpa only [ss, ts] using related.stack
  · exact sw.trans (related.process.trans tw.symm)

end BeamcProofs.Opt.Extracted.DceSimulation
