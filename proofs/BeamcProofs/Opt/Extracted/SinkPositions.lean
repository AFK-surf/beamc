import BeamcProofs.Opt.Extracted.Sink
import BeamcProofs.Opt.Extracted.ProgramSimulation

namespace BeamcProofs.Opt.Extracted.SinkPositions

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa ProgramSimulation

/-- Reference primops that the linked suffix may execute without changing
the reference heap. Several pure native forms are outside this bridge. -/
private def HeapReader : Prim → Prop
  | .move | .boxI64 | .floatBox | .floatUnbox | .isFloat _ | .bsGetPosition | .bsEnsureAtLeast ..
  | .cmpI64Eq | .cmpI64Lt | .cmpI64EqTerm | .cmpI64LtTerm
  | .makeTuple | .makeFun _ | .tupleGet _
  | .consHead | .consTail | .discard => True
  | _ => False

private def StableBlock : Block → Prop
  | .prim statement => HeapReader statement.op
  | .control (.checkReductions _) => True
  | _ => False

/-- A successful bridge projection of a production-approved suffix
instruction can only read the context heap or charge reductions. -/
private theorem kept_projection {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instr : ssa.SsaInstr} {projected : Block}
    (keeps : opt.sink.keeps_position instr = ok true)
    (linked : CoreToFullSsa.instr f base entry instr link = some projected) :
    StableBlock projected := by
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

private def HeapOutcome (heap : FullHeap) : PrimOutcome World → Prop
  | .values _ next _ => next.heap = heap
  | .failed _ next _ => next.heap = heap
  | .malformed => True

private theorem heap_reader {op : Prim} (reader : HeapReader op)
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

private theorem evaluated_heap {runtime : Runtime World} {caller : Nat} {op : Prim}
    {before after : Process World} {args values : List FullVal} {trace : Trace}
    (reader : HeapReader op) (evaluated : op.eval runtime caller before args = .values values after trace) :
    after.heap = before.heap := by
  have outcome := heap_reader reader runtime caller before args
  rw [evaluated] at outcome
  exact outcome

/-- A successful instruction within a block advances that block's PC.
The local witness records the actual decoded reference evaluation. -/
inductive LocalStep (runtime : Runtime World) : Block → State World → State World → Prop where
  | primitive {state : State World} {statement : PrimBlock} {inputs values : List FullVal}
      {process : Process World} {trace : Trace} {regs : RegFile}
      (operands : statement.args.mapM (Operand.read state.frame.regs) = some inputs)
      (evaluated : statement.op.eval runtime state.currentModule state.process inputs =
        .values values process trace)
      (bound : bindResults state.frame.regs statement.replacements values = some regs) :
      LocalStep runtime (.prim statement) state (({ state with process }).advance.withRegs regs)
  | reductions (state : State World) (cost : Nat) :
      LocalStep runtime (.control (.checkReductions cost)) state (state.charge runtime cost).2.advance

theorem LocalStep.step {runtime : Runtime World} {program : Program} {block : Block}
    {s t : State World} (takes : LocalStep runtime block s t)
    (linked : CoreToFullSsa.codeAt program s = some block) :
    ∃ trace, FullSsa.step runtime program s = .next trace t := by
  change ∃ trace, (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some code => exec runtime program s code) = TracedStep.next trace t
  rw [linked]
  cases takes with
  | primitive operands evaluated bound =>
    simp only [exec, execPrim, operands, evaluated, bound]
    exact ⟨_, rfl⟩
  | reductions => exact ⟨_, rfl⟩

private theorem LocalStep.heap {runtime : Runtime World} {step : Block} {s t : State World}
    (stable : StableBlock step) (takes : LocalStep runtime step s t) : t.process.heap = s.process.heap := by
  cases takes with
  | primitive _ evaluated _ =>
    exact evaluated_heap stable evaluated
  | reductions => rfl

/-- The actual instructions in an ordered suffix are linked to FullSsa
continuations. The bounds are the source instruction indices. -/
inductive Suffix (runtime : Runtime World) (program : Program) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (instructions : List ssa.SsaInstr) :
    Nat → State World → State World → Prop where
  | done (state : State World) : Suffix runtime program f base entry link instructions instructions.length state state
  | next {index : Nat} {s next t : State World} {instr : ssa.SsaInstr} {block : Block}
      (atIndex : instructions[index]? = some instr)
      (lowered : CoreToFullSsa.instr f base entry instr link = some block)
      (linked : CoreToFullSsa.codeAt program s = some block)
      (takes : LocalStep runtime block s next)
      (rest : Suffix runtime program f base entry link instructions (index + 1) next t) :
      Suffix runtime program f base entry link instructions index s t

theorem Suffix.steps {runtime : Runtime World} {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {instructions : List ssa.SsaInstr}
    {index : Nat} {s t : State World}
    (path : Suffix runtime program f base entry link instructions index s t) :
    ∃ trace, Steps (FullSsa.step runtime program) s trace t := by
  induction path with
  | done => exact ⟨[], .refl _⟩
  | next _ _ linked takes _ ih =>
    obtain ⟨first, step⟩ := takes.step linked
    obtain ⟨rest, steps⟩ := ih
    exact ⟨first ++ rest, .next step steps⟩

theorem Suffix.preserves_heap {runtime : Runtime World} {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {instructions : List ssa.SsaInstr}
    {index : Nat} {s t : State World}
    (path : Suffix runtime program f base entry link instructions index s t)
    (stable : ∀ i instr, index ≤ i → instructions[i]? = some instr →
      opt.sink.keeps_position instr = ok true) :
    t.process.heap = s.process.heap := by
  induction path with
  | done => rfl
  | next atIndex lowered _ takes _ ih =>
    have stepStable := kept_projection (stable _ _ (Nat.le_refl _) atIndex) lowered
    exact (ih fun i instr later found => stable i instr (by omega) found).trans (takes.heap stepStable)

end BeamcProofs.Opt.Extracted.SinkPositions
