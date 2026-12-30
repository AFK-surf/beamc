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
      finish.frame.handlers = start.frame.handlers ∧ finish.frame.caught = start.frame.caught ∧
      finish.stack = start.stack ∧ finish.process = start.process := by
  induction removed with
  | nil state => exact ⟨.refl state, agreement, rfl, by simp, rfl, rfl, rfl, rfl⟩
  | @cons rust rest start finish body defs id args value omitted enumerated defined
      translated placed resultSlot evaluated successful _ ih =>
    have dead : liveSlot entry live (slot entry id) = false := by
      rw [liveSlot_slot]
      cases marked : InterfProofs.bmem live id.val
      · rfl
      · exact False.elim (omitted (.inr ⟨defs, id, enumerated, defined, marked⟩))
    obtain ⟨one, preserved⟩ := skipped_primitive runtime start body
      agreement dead resultSlot evaluated successful
    obtain ⟨steps, regs, modAtom, pc, handlers, caught, stack, process⟩ := ih preserved
    refine ⟨.next (first := []) (rest := []) ?_ steps, regs, modAtom, ?_, handlers, caught, stack,
      process⟩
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

/-- The linked conditional selects an arm of the real Rust filter. A direct
Jump uses a constant condition and the same edge on both arms. -/
structure FilteredEdge (source target : Program) (layout : Relocation) (s t : State World) where
  sourceCond : Operand
  targetCond : Operand
  sourceYes : Edge
  sourceNo : Edge
  targetYes : Edge
  targetNo : Edge
  choose : Bool
  live : opt.util.BitSet
  entry : List ssa.ValId
  params : List ssa.ValId
  args : alloc.vec.Vec ssa.ValId
  mask : Slice Bool
  rust : ssa.SsaTerm
  out : ssa.SsaTerm
  arm : Std.U32
  put : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm
  values : List (Nat × FullVal)
  selected : opt.ir.arm_args_mut rust arm = ok (some args, put)
  run : opt.rewrite.filter_edge_args rust arm mask = ok out
  arity : params.length = args.val.length
  maskBits : mask.val = params.map (fun id => InterfProofs.bmem live id.val)
  bindings : (if choose then sourceYes else sourceNo).arguments = (params.zip args.val).map
    (fun (dst, arg) => (slot entry dst, operand entry arg))
  filtered : ∀ kept, out = put (some kept) →
    (if choose then targetYes else targetNo).arguments =
      ((params.filter (fun id => InterfProofs.bmem live id.val)).zip kept.val).map
        (fun (dst, arg) => (slot entry dst, operand entry arg))
  sourceCode : codeAt source s = some (.control (.condBr sourceCond sourceYes sourceNo))
  targetCode : codeAt target t = some (.control (.condBr targetCond targetYes targetNo))
  condition : OperandAgreement (layout.slots s.frame.point t.frame.point) sourceCond targetCond
  taken : targetCond.read t.frame.regs = some (.bool choose)
  sameSlots : Agree (liveSlot entry live) s.frame.regs t.frame.regs
  evaluated : readArguments s.frame.regs (if choose then sourceYes else sourceNo).arguments = some values
  liveOperands : ∀ dst arg, (dst, arg) ∈ params.zip args.val →
    InterfProofs.bmem live dst.val = true → InterfProofs.bmem live arg.val = true
  landed : layout.points ⟨s.currentModule, (if choose then sourceYes else sourceNo).target⟩
    ⟨t.currentModule, (if choose then targetYes else targetNo).target⟩
  needed : ∀ left right,
    layout.slots ⟨s.currentModule, (if choose then sourceYes else sourceNo).target⟩
      ⟨t.currentModule, (if choose then targetYes else targetNo).target⟩ left = some right →
    left = right ∧ liveSlot entry live left = true

/-- A filtered edge reaches the relocated destination and retains the saved
stack, process state and all live destination slots. -/
theorem FilteredEdge.match_step (runtime : Runtime World) {source target : Program}
    {layout : Relocation} {s t : State World} (edge : FilteredEdge source target layout s t)
    (related : StateAgreement layout s t) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  rcases edge with ⟨sourceCond, targetCond, sourceYes, sourceNo, targetYes, targetNo, choose,
    live, entry, params, args, mask, rust, out, arm, put, values, selected, run, arity,
    maskBits, bindings, filtered, sourceCode, targetCode, condition, taken, sameSlots,
    evaluated, liveOperands, landed, needed⟩
  let before := if choose then sourceYes else sourceNo
  let after := if choose then targetYes else targetNo
  have sourceTaken := (condition.read related.frame.regs).trans taken
  obtain ⟨st, tt, sn, tn, left, right, observed, _, _, regs⟩ := rust_arm_edge_step
    runtime s t before after live (liveSlot entry live) entry params selected run arity maskBits
    (liveSlot_slot entry live) bindings filtered sameSlots evaluated liveOperands
  obtain ⟨sp, sh, sc, ss, sw⟩ := edge_frame runtime before left
  obtain ⟨tp, th, tc, ts, tw⟩ := edge_frame runtime after right
  have sourceStep : FullSsa.step runtime source s = .next st sn := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simpa [sourceCode, FullSsa.exec, FullSsa.execTerm, sourceTaken, before] using left
  have targetStep : FullSsa.step runtime target t = .next tt tn := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simpa [targetCode, FullSsa.exec, FullSsa.execTerm, taken, after] using right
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

inductive AlignedSite (runtime : Runtime World) (source target : Program) (layout : Relocation)
    (s t : State World) : Prop where
  | ordinary : Site runtime source target layout s t → AlignedSite runtime source target layout s t
  | filteredEdge : FilteredEdge source target layout s t → AlignedSite runtime source target layout s t

private theorem AlignedSite.match_step {runtime : Runtime World} {source target : Program}
    {layout : Relocation} {s t : State World}
    (site : AlignedSite runtime source target layout s t) (related : StateAgreement layout s t) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s (FullSsa.step runtime target t) := by
  cases site with
  | ordinary site => exact site.match_step related
  | filteredEdge edge => exact edge.match_step runtime related

/-- Every function in the destination is the result of the production DCE
run at the same function-table index or is left untouched. -/
structure ProgramOutput (p q : ssa.SsaProgram) : Prop where
  sameLength : p.functions.val.length = q.functions.val.length
  functions : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → ∃ out,
    q.functions.val[i]? = some out ∧ (out = f ∨ opt.rewrite.dce f = ok out)
  atoms : p.atom_table = q.atom_table
  exports : p.exports = q.exports
  literals : p.literals = q.literals

theorem ProgramOutput.replace_function {p : ssa.SsaProgram} {index : Std.Usize}
    {source target : ssa.SsaFunction} (sourceAt : p.functions.val[index.val]? = some source)
    (run : opt.rewrite.dce source = ok target) :
    ProgramOutput p { p with functions := p.functions.set index target } := by
  refine ⟨by simp [alloc.vec.Vec.set_val_eq], ?_, rfl, rfl, rfl⟩
  intro i f read
  change ∃ out, (p.functions.set index target).val[i]? = some out ∧
    (out = f ∨ opt.rewrite.dce f = ok out)
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
  by_cases same : index.val = i
  · subst i
    have inRange : index.val < p.functions.val.length := by
      by_contra! outside
      simp [List.getElem?_eq_none outside] at sourceAt
    have eq := Option.some.inj (sourceAt.symm.trans read)
    subst f
    exact ⟨target, by simp [inRange], .inr run⟩
  · exact ⟨f, by simpa [same] using read, .inl rfl⟩

/-- An aligned operation may follow a sequence of source-only primitives
from a row of the actual extracted DCE pass. -/
inductive DceSite (runtime : Runtime World) (p q : ssa.SsaProgram)
    (source target : Program) (layout : Relocation) (s t : State World) : Prop where
  | aligned : AlignedSite runtime source target layout s t →
      DceSite runtime p q source target layout s t
  | removed {fi bi : Nat} {f out : ssa.SsaFunction} {old row : ssa.SsaBlock}
      {base : Nat} {entry : List ssa.ValId} {live : opt.util.BitSet}
      {before dead after : List ssa.SsaInstr} {middle : State World} :
      p.functions.val[fi]? = some f → q.functions.val[fi]? = some out →
      opt.rewrite.dce f = ok out →
      f.blocks.val[bi]? = some old → out.blocks.val[bi]? = some row →
      old.instrs.val = before ++ dead ++ after →
      row.instrs.val = InstDce.requiredInstructions f.val_types.deref live old.instrs.val →
      RemovedPrefix runtime source f base entry (programLink (funIndex := none) p) live dead s middle →
      Agree (liveSlot entry live) s.frame.regs t.frame.regs →
      layout.points middle.frame.point t.frame.point →
      (∀ left right, layout.slots middle.frame.point t.frame.point left = some right →
        left = right ∧ liveSlot entry live left = true) →
      AlignedSite runtime source target layout middle t →
      DceSite runtime p q source target layout s t

/-- Finite observable trace refinement for linked Rust DCE output, with
site certificates required only after matching observable prefixes. -/
theorem dce_paired_trace_refine (runtime : Runtime World) {p q : ssa.SsaProgram}
    {external : Exports} {source target : Program} (_output : ProgramOutput p q)
    (_source : program (funIndex := none) p external = some source) (_target : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (covered : ∀ s t, PairedReachable (FullSsa.step runtime source)
      (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t → DceSite runtime p q source target layout s t) :
    FullPassSound.ObservableTraceRefines (FullPassSound.executionTraces runtime target t₀)
      (FullPassSound.executionTraces runtime source s₀) := by
  apply observable_trace_refines_paired runtime source target (StateAgreement layout) s₀ t₀ start
  intro s t reached related
  cases covered s t reached related with
  | aligned site => exact site.match_step related
  | @removed _ _ _ _ _ _ _ _ _ _ _ _ middle _ _ _ _ _ _ _ removed input landed necessary site =>
    obtain ⟨finite, regs, _, _, handlers, caught, stk, proc⟩ := removed.execute input
    have frame : FrameAgreement layout middle.frame t.frame := by
      refine ⟨landed, ?_, handlers.trans related.frame.sourceHandlers, related.frame.targetHandlers,
        caught.trans related.frame.sourceCaught, related.frame.targetCaught⟩
      intro left right selected
      obtain ⟨rfl, live⟩ := necessary left right selected
      exact regs left live
    have next : StateAgreement layout middle t :=
      ⟨frame, by simpa only [stk] using related.stack, by simpa only [proc] using related.process⟩
    exact (site.match_step next).prepend_silent finite

theorem dce_reachable_trace_refine (runtime : Runtime World) {p q : ssa.SsaProgram}
    {external : Exports} {source target : Program} (output : ProgramOutput p q)
    (sourceLink : program (funIndex := none) p external = some source) (targetLink : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (covered : ∀ s t, Reachable (FullSsa.step runtime source) s₀ s →
      Reachable (FullSsa.step runtime target) t₀ t →
      StateAgreement layout s t → DceSite runtime p q source target layout s t) :
    FullPassSound.ObservableTraceRefines (FullPassSound.executionTraces runtime target t₀)
      (FullPassSound.executionTraces runtime source s₀) :=
  dce_paired_trace_refine runtime output sourceLink targetLink layout s₀ t₀ start
    (fun s t paired => covered s t paired.reachable.1 paired.reachable.2)

theorem dce_program_trace_refine (runtime : Runtime World) {p q : ssa.SsaProgram}
    {external : Exports} {source target : Program} (output : ProgramOutput p q)
    (sourceLink : program (funIndex := none) p external = some source) (targetLink : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (covered : ∀ s t, StateAgreement layout s t → DceSite runtime p q source target layout s t) :
    FullPassSound.ObservableTraceRefines (FullPassSound.executionTraces runtime target t₀)
      (FullPassSound.executionTraces runtime source s₀) :=
  dce_reachable_trace_refine runtime output sourceLink targetLink layout s₀ t₀ start
    (fun s t _ _ => covered s t)

end BeamcProofs.Opt.Extracted.DceSimulation
