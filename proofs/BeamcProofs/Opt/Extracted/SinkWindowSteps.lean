import BeamcProofs.Opt.Extracted.SinkSimulation
/-
  Single steps that a source window of a moved box goes through.

  A lowered box, float box or position read that steps has read a correctly
  typed operand (`moved_step`). The projections of the instructions a moved
  position read may pass, and the conditional edge into the destination row,
  keep the heap (`HeapBlock.step`).
-/

namespace BeamcProofs.Opt.Extracted.SinkSimulation
open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa ProgramSimulation

/-- The outcome of a moved form: its value read, a malformed call, or a failure
that keeps the process. -/
theorem moved_eval_cases {op : Prim} (moved : op = .boxI64 ∨ op = .floatBox ∨ op = .bsGetPosition)
    (runtime : Runtime World) (caller : Nat) (process : Process World) (args : List FullVal) :
    (∃ value, ReadValue process op args value ∧ op.eval runtime caller process args = .values [value] process []) ∨
      op.eval runtime caller process args = .malformed ∨
      ∃ exc, op.eval runtime caller process args = .failed exc process [] := by
  rcases moved with rfl | rfl | rfl
  · rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact .inr (.inl rfl)
    · cases a
      case i64 value => exact .inl ⟨_, .integer value, rfl⟩
      all_goals exact .inr (.inl rfl)
    · exact .inr (.inl (by cases a <;> rfl))
  · rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact .inr (.inl rfl)
    · cases a
      case f64 bits => exact .inl ⟨_, .float bits, rfl⟩
      all_goals exact .inr (.inl rfl)
    · exact .inr (.inl (by cases a <;> rfl))
  · rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact .inr (.inl rfl)
    · cases a
      case matchCtx address =>
        cases live : process.heap[address]? with
        | some ctx =>
          refine .inl ⟨_, .position live, ?_⟩
          exact (ReadValue.position live).eval runtime caller
        | none =>
          refine .inr (.inr ⟨badarg, ?_⟩)
          change (match process.heap[address]?.map (address, ·) with
            | some (_, found) => PrimOutcome.values [.int found.position] process []
            | none => .failed badarg process []) = _
          simp [live]
      all_goals exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inl rfl)

/-- An exception that the current frame does not catch drops at least one caller. -/
theorem unwind_handlerless_stack {process : Process World} {exc : Exception} {frame : Frame}
    {stack : List Continuation} {trace : Trace} {after : State World}
    (empty : frame.handlers = []) (resumed : unwind process exc frame stack = .next trace after) :
    after.stack.length < stack.length := by
  induction stack generalizing frame with
  | nil =>
    rw [unwind.eq_def] at resumed
    dsimp only at resumed
    rw [empty] at resumed
    cases resumed
  | cons caller rest ih =>
    rw [unwind.eq_def] at resumed
    dsimp only at resumed
    rw [empty] at resumed
    dsimp only at resumed
    cases edge : caller.callHandler with
    | some handler =>
      rw [edge] at resumed
      simp only [TracedStep.next.injEq] at resumed
      obtain ⟨_, rfl⟩ := resumed
      simp
    | none =>
    rw [edge] at resumed
    dsimp only at resumed
    cases callerHandlers : caller.frame.handlers with
    | nil =>
      have := ih callerHandlers resumed
      simp only [List.length_cons]
      omega
    | cons handler others =>
      rw [unwind.eq_def] at resumed
      dsimp only at resumed
      rw [callerHandlers] at resumed
      simp only [TracedStep.next.injEq] at resumed
      obtain ⟨_, rfl⟩ := resumed
      simp

/-- **A moved form that steps read its value.** A local step of a lowered
box, float box or position read reads its operands, finds a correctly typed
value and writes it to its destination. -/
theorem moved_step {runtime : Runtime World} {program : Program} {s first : State World} {trace : Trace}
    {op : Prim} {operands : List Operand} {dst : Nat}
    (code : (program.blocks s.currentModule)[s.frame.point.pc]? = some (.prim ⟨op, operands, [dst], none⟩))
    (moved : op = .boxI64 ∨ op = .floatBox ∨ op = .bsGetPosition) (handlers : s.frame.handlers = [])
    (takes : FullPassSound.ssaLocalStep runtime program s = .next trace first) :
    ∃ args value, operands.mapM (Operand.read s.frame.regs) = some args ∧ ReadValue s.process op args value ∧
      first = s.advance.withRegs (s.frame.regs.write dst value) := by
  obtain ⟨full, _, sameStack, _⟩ := FullPassSound.scopedStep_next.mp takes
  change (match (program.blocks s.currentModule)[s.frame.point.pc]? with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _ at full
  rw [code] at full
  cases readArgs : operands.mapM (Operand.read s.frame.regs) with
  | none => simp [exec, execPrim, readArgs] at full
  | some args =>
    rcases moved_eval_cases moved runtime s.currentModule s.process args with
      ⟨value, read, evaluated⟩ | malformed | ⟨exc, failed⟩
    · refine ⟨args, value, rfl, read, ?_⟩
      simp [exec, execPrim, readArgs, evaluated, bindResults, State.withRegs, State.advance] at full
      rw [← full.2]
      rfl
    · simp [exec, execPrim, readArgs, malformed] at full
    · simp only [exec, execPrim, readArgs, failed, TracedStep.prepend] at full
      change (State.raise { s with process := s.process } exc).prepend [] = _ at full
      cases raised : State.raise { s with process := s.process } exc with
      | next tr st =>
        rw [raised] at full
        simp only [TracedStep.prepend, TracedStep.next.injEq] at full
        obtain ⟨_, rfl⟩ := full
        have shorter := unwind_handlerless_stack (frame := s.frame) handlers raised
        rw [← sameStack] at shorter
        exact absurd shorter (Nat.lt_irrefl _)
      | _ => rw [raised] at full; simp [TracedStep.prepend] at full


/-- Primitives that keep the heap, as in `SinkPositions`. -/
def HeapReader : Prim → Prop
  | .move | .boxI64 | .floatBox | .floatUnbox | .isFloat _ | .bsGetPosition | .bsEnsureAtLeast ..
  | .cmpI64Eq | .cmpI64Lt | .cmpI64EqTerm | .cmpI64LtTerm
  | .makeTuple | .makeFun _ | .tupleGet _
  | .consHead | .consTail | .discard => True
  | _ => False

/-- Blocks whose steps keep the heap: the projections of the instructions a
moved position read may pass, and the conditional edges of a terminator. -/
def HeapBlock : Block → Prop
  | .prim statement => HeapReader statement.op
  | .control (.checkReductions _) => True
  | .control (.condBr ..) => True
  | _ => False

/-- An instruction a moved position read may pass lowers to a heap block. -/
theorem kept_heap_block {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instr : ssa.SsaInstr} {projected : Block}
    (keeps : opt.sink.keeps_position instr = ok true)
    (linked : CoreToFullSsa.instr f base entry instr link = some projected) :
    HeapBlock projected := by
  cases instr <;> simp [opt.sink.keeps_position, opt.ir.is_pure, bind_ok] at keeps
  all_goals try {
    have equal := Option.some.inj linked
    subst projected
    exact True.intro }
  all_goals simp only [CoreToFullSsa.instr] at linked
  case Prim dsts op args exit =>
    split at linked
    · simp [opt.ir.is_pure_prim, bind_ok] at keeps
    · obtain ⟨translated, opcode, continuation⟩ := Option.bind_eq_some_iff.mp linked
      obtain ⟨failure, _, result⟩ := Option.bind_eq_some_iff.mp continuation
      have equal : Block.prim ⟨CoreToFullSsa.resultRep f dsts.val translated,
          args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry),
          failure⟩ = projected := Option.some.inj result
      subst projected
      change HeapReader (CoreToFullSsa.resultRep f dsts.val translated)
      suffices reads : HeapReader translated by
        cases translated <;> simp_all [HeapReader, CoreToFullSsa.resultRep]
      cases op <;> cases exit <;> simp [opt.ir.is_pure_prim, bind_ok] at keeps
      all_goals simp [CoreToFullSsa.prim] at opcode
      all_goals first
        | (subst translated; exact True.intro)
        | (split at opcode <;> first | contradiction | (cases Option.some.inj opcode; exact True.intro))
  case MakeCons => contradiction
  case ConstSmall =>
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp linked
    cases Option.some.inj result
    exact True.intro
  case ConstFloatBits =>
    split at linked <;> first | contradiction | (cases Option.some.inj linked; exact True.intro)
  case CmpEq | CmpLt =>
    split at linked
    · obtain ⟨op, selected, lowered⟩ := Option.map_eq_some_iff.mp linked
      subst projected
      unfold CoreToFullSsa.intComparison at selected
      split at selected <;> first | contradiction | (cases Option.some.inj selected; exact True.intro)
    · contradiction
  case ConstLiteral =>
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp linked
    split at result
    · obtain ⟨_, _, projected⟩ := Option.bind_eq_some_iff.mp result
      cases Option.some.inj projected
      exact True.intro
    · contradiction
  case MakeFun =>
    obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
    obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
    split at linked <;> first | contradiction | (cases Option.some.inj linked; exact True.intro)

/-- The heap after a primitive outcome. -/
def HeapOutcome (heap : FullHeap) : PrimOutcome World → Prop
  | .values _ next _ => next.heap = heap
  | .failed _ next _ => next.heap = heap
  | .malformed => True

/-- A heap reader keeps the heap. -/
theorem heap_reader {op : Prim} (reader : HeapReader op)
    (runtime : Runtime World) (caller : Nat) (process : Process World) (args : List FullVal) :
    HeapOutcome process.heap (op.eval runtime caller process args) := by
  cases op <;> simp only [HeapReader] at reader
  case bsEnsureAtLeast width unit boxed =>
    rcases args with _ | ⟨value, _ | ⟨_, _⟩⟩
    · exact True.intro
    · cases value <;> try rfl
      case matchCtx address =>
        cases live : process.heap[address]? with
        | none =>
          rw [Prim.eval_bsEnsureAtLeast_missing runtime caller boxed live]
          rfl
        | some ctx =>
          rw [Prim.eval_bsEnsureAtLeast runtime caller boxed live]
          rfl
    · exact True.intro
  all_goals try rfl
  all_goals rcases args with _ | ⟨left, _ | ⟨right, _ | ⟨_, _⟩⟩⟩
  all_goals try first | rfl | exact True.intro
  all_goals cases left <;> try first | rfl | exact True.intro
  all_goals try (cases right <;> first | rfl | exact True.intro)
  case tuple values =>
    rename_i index
    cases found : values[index]? <;> simp [Prim.eval, found, HeapOutcome]
  case matchCtx address =>
    change HeapOutcome process.heap (match process.heap[address]?.map (address, ·) with
      | some (_, ctx) => .values [.int ctx.position] process
      | none => .failed _ process)
    cases process.heap[address]? <;> simp [HeapOutcome]

/-- Unwinding keeps the process. -/
theorem unwind_process {process : Process World} {exc : Exception} {frame : Frame}
    {stack : List Continuation} {trace : Trace} {after : State World}
    (resumed : unwind process exc frame stack = .next trace after) : after.process = process := by
  induction stack generalizing frame with
  | nil =>
    rw [unwind.eq_def] at resumed
    dsimp only at resumed
    split at resumed
    · simp only [TracedStep.next.injEq] at resumed
      rw [← resumed.2]
    · cases resumed
  | cons caller rest ih =>
    rw [unwind.eq_def] at resumed
    dsimp only at resumed
    split at resumed
    · simp only [TracedStep.next.injEq] at resumed
      rw [← resumed.2]
    · split at resumed
      · simp only [TracedStep.next.injEq] at resumed
        rw [← resumed.2]
      · exact ih resumed

/-- A jump keeps the heap. -/
theorem jump_heap {runtime : Runtime World} {s t : State World} {pc : Nat} {trace : Trace}
    (jumped : jump runtime s pc = .next trace t) : t.process.heap = s.process.heap := by
  unfold jump at jumped
  split at jumped <;> simp only [TracedStep.next.injEq] at jumped <;> rw [← jumped.2] <;> rfl

/-- A continuing step of a heap block keeps the heap. -/
theorem HeapBlock.step {runtime : Runtime World} {program : Program} {block : Block}
    (stable : HeapBlock block) {s t : State World} {trace : Trace}
    (takes : exec runtime program s block = .next trace t) : t.process.heap = s.process.heap := by
  cases block with
  | ext _ => exact stable.elim
  | prim body =>
    change HeapReader body.op at stable
    simp only [exec, execPrim] at takes
    split at takes
    · cases takes
    · rename_i args _
      have outcome := heap_reader stable runtime s.currentModule s.process args
      split at takes
      · cases takes
      · rename_i defs process tr evaluated
        rw [evaluated] at outcome
        split at takes
        · simp only [TracedStep.next.injEq] at takes
          rw [← takes.2]
          exact outcome
        · cases takes
      · rename_i exc process tr evaluated
        rw [evaluated] at outcome
        split at takes
        · cases jumped : jump runtime { s with process } _ with
          | next tr' st =>
            rw [jumped] at takes
            simp only [TracedStep.prepend, TracedStep.next.injEq] at takes
            rw [← takes.2, jump_heap jumped]
            exact outcome
          | _ => rw [jumped] at takes; cases takes
        · cases raised : State.raise { s with process } exc with
          | next tr' st =>
            rw [raised] at takes
            simp only [TracedStep.prepend, TracedStep.next.injEq] at takes
            rw [← takes.2, unwind_process raised]
            exact outcome
          | _ => rw [raised] at takes; cases takes
  | control term =>
    cases term <;> simp only [HeapBlock] at stable
    case checkReductions cost =>
      simp only [exec, execTerm, TracedStep.next.injEq] at takes
      rw [← takes.2]
      rfl
    case condBr condition yes no =>
      simp only [exec, execTerm] at takes
      split at takes
      · unfold execEdge at takes
        split at takes
        · cases takes
        · rw [jump_heap takes]
          rfl
      · cases takes

end BeamcProofs.Opt.Extracted.SinkSimulation
