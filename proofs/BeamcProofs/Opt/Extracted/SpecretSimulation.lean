import BeamcProofs.Opt.Extracted.InlineSimulation
import BeamcProofs.Opt.Extracted.SpecretCandidate
import BeamcProofs.Opt.FullPassSound.Spec

namespace BeamcProofs.Opt.Extracted.Specret

open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open InlineSimulation LiftCfgSimulation ProgramSimulation

variable {World : Type}

/-- The shadow operation and boxing its result compute the original
Term integer. This reuses the checked arithmetic proof of loop versioning. -/
theorem checked_shadow (runtime : Runtime World) (caller : Nat) (p : Process World)
    (op : I64Op) (a b : Int64)
    (bound : Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧ op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt) :
    ∃ raw, Prim.eval runtime caller p (.checkedI64 op) [.i64 a, .i64 b] = .values [.i64 raw] p ∧
      Prim.eval runtime caller p .boxI64 [.i64 raw] = .values [.int (op.eval a.toInt b.toInt)] p := by
  obtain ⟨raw, checked, boxed⟩ := LoopVersioning.checked_boxed_result runtime caller p op a b bound
  refine ⟨raw, checked, boxed.trans ?_⟩
  have same : LoopVersioning.boxedArithmetic op = op.boxedPrim := by cases op <;> rfl
  rw [same]
  exact Prim.eval_boxedPrim_int _ _ _ op _ _ (intFits_int64_op op a b)

/-- Arithmetic overflow transfers to the worker's sentinel block without
modifying the process or adding any primitive event. -/
theorem checked_abandon (runtime : Runtime World) (caller : Nat) (p : Process World)
    (op : I64Op) (a b : Int64)
    (overflow : ¬ (Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt)) :
    Prim.eval runtime caller p (.checkedI64 op) [.i64 a, .i64 b] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ p := by
  change (if _ then _ else _) = _
  rw [ite_eq_right overflow]

/-- A successful final unbox yields precisely the integer already held by
the original Term return. -/
theorem unbox_shadow (runtime : Runtime World) (caller : Nat) (p : Process World)
    {value : FullVal} {raw : Int64}
    (unbox : Prim.eval runtime caller p .unboxI64 [value] = .values [.i64 raw] p) :
    value = .int raw.toInt := by
  cases value <;> try contradiction
  rename_i integer
  change (if fixMin ≤ integer ∧ integer ≤ fixMax then
    PrimOutcome.values [.i64 (Int64.ofInt integer)] p [] else PrimOutcome.failed badarg p []) = _ at unbox
  split at unbox
  · rename_i inFixnum
    injection unbox with values
    have same : Int64.ofInt integer = raw := by simpa using values
    have bounds : -(2 ^ 63 : Int) ≤ integer ∧ integer < 2 ^ 63 := by
      simp only [fixMin, fixMax] at inFixnum
      omega
    rw [← same, Int64.toInt_ofInt_of_le bounds.1 bounds.2]
  · contradiction

/-- The replayable primitive forms reached by this version of the frozen
CoreSSA bridge are float tests and conversions. Their outcomes leave the
process unchanged, including failed unboxes. -/
theorem replayable_primitive_effect (runtime : Runtime World) (caller : Nat) (process : Process World)
    {op : BeamcCore.Opt.ssa.PrimOp} {translated : Prim} (args : List FullVal)
    (pure : BeamcCore.Opt.opt.ir.is_pure_prim op = Aeneas.Std.Result.ok true)
    (linked : CoreToFullSsa.prim op = some translated) :
    match translated.eval runtime caller process args with
    | .values _ next trace | .failed _ next trace => next = process ∧ trace = []
    | .malformed => True := by
  have supported : translated = .isFloat false ∨ translated = .floatBox ∨ translated = .floatUnbox := by
    cases op <;> simp_all [BeamcCore.Opt.opt.ir.is_pure_prim, CoreToFullSsa.prim]
    case TypeTest kind => cases kind <;> simp_all
  rcases args with _ | ⟨value, _ | ⟨_, _⟩⟩
  · rcases supported with rfl | rfl | rfl <;> trivial
  · rcases supported with rfl | rfl | rfl <;> cases value <;> first | exact ⟨rfl, rfl⟩ | trivial
  · rcases supported with rfl | rfl | rfl <;> cases value <;> trivial

/-- A replay step has no language event and keeps the input process except
for scheduler reductions. It records the actual FullSsa transition. -/
structure ReplayStep (runtime : Runtime World) (program : Program)
    (before after : State World) : Prop where
  transition : ∃ tr, step runtime program before = .next tr after ∧ eraseInternalEvents tr = []
  process : after.process = { before.process with reds := after.process.reds }

theorem ReplayStep.control {runtime : Runtime World} {program : Program} {before after : State World}
    {cost : Nat} (control : ControlStep runtime program before cost after)
    (state : after.process = { before.process with reds := after.process.reds }) :
    ReplayStep runtime program before after := by
  refine ⟨⟨_, control.step_eq, ?_⟩, state⟩
  simpa only [chargePath, List.append_nil] using
    UnrollSimulation.erase_charges runtime.sliceReds before.process.reds [cost]

theorem ReplayStep.primitive {runtime : Runtime World} {program : Program} {state : State World}
    {block : PrimBlock} {args values : List FullVal} {regs : RegFile}
    (code : CoreToFullSsa.codeAt program state = some (.prim block))
    (read : block.args.mapM (Operand.read state.frame.regs) = some args)
    (eval : block.op.eval runtime state.currentModule state.process args = .values values state.process)
    (write : bindResults state.frame.regs block.replacements values = some regs) :
    ReplayStep runtime program state (state.advance.withRegs regs) := by
  refine ⟨⟨[], ?_, rfl⟩, rfl⟩
  change (match CoreToFullSsa.codeAt program state with
    | none => TracedStep.stuck | some b => exec runtime program state b) = _
  rw [code]
  simp only [exec, execPrim, read, eval, write]

/-- Heap checks in a replayable body emit only internal GC events. -/
theorem ReplayStep.heap_check {runtime : Runtime World} {program : Program} {state : State World}
    {words : Nat} (code : CoreToFullSsa.codeAt program state =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩)) :
    ReplayStep runtime program state state.advance := by
  refine ⟨⟨[.evGcSafepoint words], ?_, rfl⟩, rfl⟩
  change (match CoreToFullSsa.codeAt program state with
    | none => TracedStep.stuck | some b => exec runtime program state b) = _
  rw [code]
  rfl

theorem ReplayStep.failure {runtime : Runtime World} {program : Program} {state : State World}
    {block : PrimBlock} {args : List FullVal} {exception : Exception} {destination : Nat}
    (code : CoreToFullSsa.codeAt program state = some (.prim block))
    (read : block.args.mapM (Operand.read state.frame.regs) = some args)
    (eval : block.op.eval runtime state.currentModule state.process args = .failed exception state.process)
    (sentinel : block.failBlock = some destination) :
    let cost := if destination ≤ state.frame.point.pc then 1 else 0
    let budget := (charge runtime.sliceReds state.process.reds cost).2
    ReplayStep runtime program state { state.atPc destination with process := { state.process with reds := budget } } := by
  dsimp only
  apply ReplayStep.control (cost := if destination ≤ state.frame.point.pc then 1 else 0)
  · refine ⟨?_, rfl⟩
    change (match CoreToFullSsa.codeAt program state with
      | none => TracedStep.stuck | some b => exec runtime program state b) = _
    rw [code]
    simp only [exec, execPrim, read, eval, sentinel, TracedStep.prepend, List.nil_append]
    by_cases backwards : destination ≤ state.frame.point.pc <;> simp [jump, backwards, State.charge, State.atPc, charge]
  · rfl

/-- A worker call preserves the wrapper's continuation and process state
apart from its actual call charge. Its raw arguments pass the ABI check. -/
theorem ReplayStep.worker_call {runtime : Runtime World} {program : Program} {state : State World}
    {entry : Nat} {reps : List CallRep} {operands : List Operand} {slots : List Nat}
    {values : List FullVal}
    (code : CoreToFullSsa.codeAt program state = some (.control (.callWorker entry reps operands (.keepMany slots))))
    (read : operands.mapM (Operand.read state.frame.regs) = some values)
    (abi : CallRep.acceptsAll reps values = true) :
    let saved : Continuation := ⟨state.advance.frame, 0, some slots, none⟩
    let worker : State World :=
      ⟨⟨⟨state.currentModule, entry⟩, fun i => values[i]?, [], none⟩, saved :: state.stack,
        (state.charge runtime 1).2.process⟩
    ReplayStep runtime program state worker := by
  dsimp only
  apply ReplayStep.control (cost := 1)
  · refine ⟨?_, rfl⟩
    change (match CoreToFullSsa.codeAt program state with
      | none => TracedStep.stuck | some b => exec runtime program state b) = _
    rw [code]
    simp only [exec, execTerm, read, abi, ite_true, callLocal, enterCall, TracedStep.prepend, List.append_nil]
    rfl
  · rfl

/-- The pair is written into the saved wrapper frame. Successful and
abandoned attempts pop their speculative continuation in the same way. -/
theorem ReplayStep.worker_return {runtime : Runtime World} {program : Program} {state : State World}
    {operands : List Operand} {caller : Continuation} {rest : List Continuation}
    {value status : Int64} {registers : RegFile}
    (code : CoreToFullSsa.codeAt program state = some (.control (.retMany operands)))
    (read : operands.mapM (Operand.read state.frame.regs) = some [.i64 value, .i64 status])
    (stack : state.stack = caller :: rest)
    (returned : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [.i64 value, .i64 status] = some registers) :
    ReplayStep runtime program state ⟨{ caller.frame with regs := registers }, rest, state.process⟩ := by
  exact ReplayStep.control (control_return_step runtime program state code read stack returned) rfl

/-- The wrapper tests the unboxed status, selecting the fallback for zero
and the boxed return for one. -/
theorem status_test (runtime : Runtime World) (caller : Nat) (process : Process World) (success : Bool) :
    Prim.eval runtime caller process .cmpI64Eq [.i64 (if success then 1 else 0), .i64 0] =
      .values [.bool (!success)] process := by
  cases success <;> rfl

/-- Every entry argument outside the two worker result slots survives the
return in the saved wrapper frame. -/
theorem return_preserves_input {before after : RegFile} {slots : List Nat} {values : List FullVal}
    {input : Nat} (write : before.writeMany slots values = some after) (disjoint : input ∉ slots) :
    after input = before input :=
  (RegisterEffect.writeMany write).unchanged input disjoint

/-- The selected branch and its parallel argument transfer charge exactly
the normal FullSsa edge. The rest of the process stays in place. -/
theorem ReplayStep.branch {runtime : Runtime World} {program : Program} {state : State World}
    {condition : Operand} {yes no : Edge} {choose : Bool} {bindings : List (Nat × FullVal)}
    (code : CoreToFullSsa.codeAt program state = some (.control (.condBr condition yes no)))
    (read : condition.read state.frame.regs = some (.bool choose))
    (args : InstDceFull.readArguments state.frame.regs (if choose then yes else no).arguments = some bindings) :
    let edge := if choose then yes else no
    let cost := if edge.target ≤ state.frame.point.pc then 1 else 0
    let next := (state.withRegs (InstDceFull.writeArguments state.frame.regs bindings)).atPc edge.target
    let budget := (charge runtime.sliceReds state.process.reds cost).2
    ReplayStep runtime program state {next with process := {next.process with reds := budget}} := by
  exact ReplayStep.control (control_edge_step runtime program state code read args) rfl

/-- The speculative prefix may include arbitrarily many linked self calls
and returns. The transitive closure preserves its process and erases all
attempt events while keeping an actual target run. -/
inductive Replay (runtime : Runtime World) (program : Program) : State World → State World → Prop where
  | refl (state) : Replay runtime program state state
  | step {before current after} : ReplayStep runtime program before current →
      Replay runtime program current after → Replay runtime program before after

theorem Replay.run {runtime : Runtime World} {program : Program} {before after : State World}
    (replay : Replay runtime program before after) :
    (∃ tr, Steps (FullSsa.step runtime program) before tr after ∧ eraseInternalEvents tr = []) ∧
    after.process = { before.process with reds := after.process.reds } := by
  induction replay with
  | refl state => exact ⟨⟨[], .refl state, rfl⟩, rfl⟩
  | step first _ ih =>
    obtain ⟨⟨events, transition, hidden⟩, process⟩ := first
    obtain ⟨⟨rest, suffix, invisible⟩, restored⟩ := ih
    refine ⟨⟨events ++ rest, .next transition suffix, by simp [eraseInternalEvents_append, hidden, invisible]⟩, ?_⟩
    conv_lhs => rw [restored, process]

/-- After a failed attempt and a replayed original body, the composed
trace has precisely the original body's visible events. -/
theorem Replay.before_original {runtime : Runtime World} {program : Program}
    {before retry after : State World} {events : Trace}
    (attempt : Replay runtime program before retry)
    (original : Steps (FullSsa.step runtime program) retry events after) :
    ∃ combined, Steps (FullSsa.step runtime program) before combined after ∧
      eraseInternalEvents combined = eraseInternalEvents events := by
  obtain ⟨⟨seen, prefixRun, hidden⟩, _⟩ := attempt.run
  exact ⟨seen ++ events, prefixRun.append original, by simp [eraseInternalEvents_append, hidden]⟩

end BeamcProofs.Opt.Extracted.Specret
