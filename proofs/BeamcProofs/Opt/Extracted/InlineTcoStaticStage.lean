import BeamcProofs.Opt.Extracted.InlineTcoExecution
import BeamcProofs.Opt.Extracted.TcoDriver
import BeamcProofs.Opt.Extracted.BsmVerifiedStatic
import BeamcProofs.Opt.Extracted.CleanupStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.InlineReturn

open BeamcProofs.Spec FullMachine FullSsa FullPassSound

/-- A direct call into a literal-return helper, followed by returning its
single result to the external caller. -/
structure CallerRows (program : Program) (entry : Point) (arity : Nat) (value : FullVal) : Prop where
  rows : ∃ callee arg result localValue : Nat,
    arg < arity ∧
    (program.blocks entry.modAtom)[entry.pc]? =
      some (.control (.callDirect callee [.param (arg + 1)] (.keepMany [result]))) ∧
    (program.blocks entry.modAtom)[callee]? = some (.prim ⟨.move, [.constant value], [localValue], none⟩) ∧
    (program.blocks entry.modAtom)[callee + 1]? = some (.control (.retMany [.param (localValue + 1)])) ∧
    (program.blocks entry.modAtom)[entry.pc + 1]? = some (.control (.retMany [.param (result + 1)]))

private def jumpRow (edge : Edge) : Block :=
  .control (.condBr (.constant (.bool true)) edge edge)

/-- The inline splice jumps to its copied literal body. The body passes the
value to the original return continuation via the lowered edge copy. -/
structure SpliceRows (program : Program) (entry : Point) (value : FullVal) : Prop where
  rows : ∃ body tail localValue result : Nat,
    (program.blocks entry.modAtom)[entry.pc]? = some (jumpRow ⟨body, []⟩) ∧
    (program.blocks entry.modAtom)[body]? = some (.prim ⟨.move, [.constant value], [localValue], none⟩) ∧
    (program.blocks entry.modAtom)[body + 1]? = some (jumpRow ⟨tail, [(result, .param (localValue + 1))]⟩) ∧
    (program.blocks entry.modAtom)[tail]? = some (.control (.retMany [.param (result + 1)]))

/-- Check both exact lowerings at every resolved external entry. -/
structure Checked (source target : Program) : Prop where
  exports : target.exports = source.exports
  signatures : funSignatures target.funs = funSignatures source.funs
  atoms : target.atomTable = source.atomTable
  rows : ∀ call : ExportedCall, ∀ entry, call.entry source = some entry →
    ∃ value, CallerRows source entry call.args.length value ∧ SpliceRows target entry value

private inductive Returns (run : State World → TracedStep (State World)) (value : FullVal) :
    State World → Prop where
  | done {state} (step : run state = .done [.evReturn value] (.returned value)) : Returns run value state
  | next {state following trace} (step : run state = .next trace following)
      (hidden : eraseRuntimeEvents trace = []) (rest : Returns run value following) : Returns run value state

private theorem Returns.trace {run : State World → TracedStep (State World)} {value : FullVal}
    {start : State World} (path : Returns run value start) (fuel : Nat) :
    eraseRuntimeEvents (TracedStep.run run fuel start).1 = [] ∨
      eraseRuntimeEvents (TracedStep.run run fuel start).1 = [.evReturn value] := by
  induction path generalizing fuel with
  | done finish => cases fuel <;> simp [TracedStep.run, finish, eraseRuntimeEvents]
  | next step hidden _ ih =>
    cases fuel with
    | zero => exact .inl rfl
    | succ fuel =>
      simpa only [TracedStep.run, step, eraseRuntimeEvents_append, hidden, List.nil_append] using ih fuel

private theorem Returns.completed {run : State World → TracedStep (State World)} {value : FullVal}
    {start : State World} (path : Returns run value start) :
    ∃ fuel, eraseRuntimeEvents (TracedStep.run run fuel start).1 = [.evReturn value] := by
  induction path with
  | done finish => exact ⟨1, by simp [TracedStep.run, finish, eraseRuntimeEvents]⟩
  | next step hidden _ ih =>
    obtain ⟨fuel, done⟩ := ih
    exact ⟨fuel + 1, by simp only [TracedStep.run, step, eraseRuntimeEvents_append, hidden, List.nil_append, done]⟩

private theorem Returns.not_infinite {run : State World → TracedStep (State World)} {value : FullVal}
    {start : State World} (path : Returns run value start) (states : Nat → State World)
    (events : Nat → Trace) (infinite : InfiniteRun run start states events) : False := by
  induction path generalizing states events with
  | done finish =>
    have first := infinite.2 0
    rw [infinite.1, finish] at first
    cases first
  | next step _ _ ih =>
    have first := infinite.2 0
    rw [infinite.1, step] at first
    injection first with _ landed
    exact ih (fun i => states (i + 1)) (fun i => events (i + 1))
      ⟨landed.symm, fun i => infinite.2 (i + 1)⟩

private theorem charge_hidden (slice budget cost : Nat) :
    eraseRuntimeEvents (charge slice budget cost).1 = [] := by
  unfold charge
  split <;> simp [yieldTrace, eraseRuntimeEvents]

private def atRow (moduleId pc : Nat) (process : Process World) (regs : RegFile) : State World :=
  ⟨⟨⟨moduleId, pc⟩, regs, [], none⟩, [], process⟩

private theorem step_at (runtime : Runtime World) (program : Program) (state : State World) {row : Block}
    (fetched : (program.blocks state.currentModule)[state.frame.point.pc]? = some row) :
    step runtime program state = exec runtime program state row := by
  simp only [step, fetched]

private theorem move_step (runtime : Runtime World) {program : Program} {state : State World}
    {slot : Nat} {value : FullVal}
    (row : (program.blocks state.currentModule)[state.frame.point.pc]? =
      some (.prim ⟨.move, [.constant value], [slot], none⟩)) :
    step runtime program state = .next [] (state.advance.withRegs (state.frame.regs.write slot value)) := by
  rw [step_at runtime program state row]
  simp [exec, execPrim, Operand.read, Prim.eval, bindResults]

private theorem ret_done (runtime : Runtime World) {program : Program} {moduleId pc slot : Nat}
    {process : Process World} {regs : RegFile} {value : FullVal}
    (row : (program.blocks moduleId)[pc]? = some (.control (.retMany [.param (slot + 1)])))
    (read : regs slot = some value) : Returns (step runtime program) value (atRow moduleId pc process regs) := by
  refine .done ?_
  simp [step, atRow, State.currentModule, row, exec, execTerm, Operand.read, read, returnValues]

private theorem CallerRows.returns (runtime : Runtime World) {source : Program} {entry : Point}
    {args : List FullVal} {value : FullVal} (checks : CallerRows source entry args.length value)
    (process : Process World) :
    Returns (step runtime source) value (State.initial entry process args) := by
  obtain ⟨callee, arg, result, localValue, inside, callRow, move, helperReturn, callerReturn⟩ := checks.rows
  let initial := State.initial entry process args
  let charged := (initial.charge runtime 1)
  let caller := charged.2.advance.frame
  let helper : State World :=
    ⟨⟨⟨entry.modAtom, callee⟩, fun slot => [args[arg]'inside][slot]?, [], none⟩,
      [⟨caller, 0, some [result]⟩], charged.2.process⟩
  have call : step runtime source initial = .next charged.1 helper := by
    have rowAt : (source.blocks initial.currentModule)[initial.frame.point.pc]? =
        some (.control (.callDirect callee [.param (arg + 1)] (.keepMany [result]))) := callRow
    rw [step_at runtime source initial rowAt]
    simp [exec, execTerm, callLocal, charged, caller, helper, Operand.read, initial, State.initial,
      State.charge, State.currentModule, enterCall, List.getElem?_eq_getElem inside, TracedStep.prepend]
  let returned := atRow entry.modAtom (entry.pc + 1) charged.2.process
    (RegFile.write (fun slot => args[slot]?) result value)
  refine .next call (charge_hidden _ _ _) <|
    .next (move_step runtime (state := helper) move) rfl (.next (following := returned) (trace := []) ?_ rfl ?_)
  · let mounted := helper.advance.withRegs (helper.frame.regs.write localValue value)
    change step runtime source mounted = .next [] returned
    have rowAt : (source.blocks mounted.currentModule)[mounted.frame.point.pc]? =
        some (.control (.retMany [.param (localValue + 1)])) := helperReturn
    rw [step_at runtime source _ rowAt]
    simp [exec, execTerm, Operand.read, mounted, helper, caller, charged, initial, State.initial, State.advance,
      State.atPc, State.withRegs, State.charge, RegFile.write, RegFile.writeMany, returnValues, atRow, returned]
  · exact ret_done runtime callerReturn (by simp [RegFile.write])

private theorem jump_returns (runtime : Runtime World) {target : Program} {m pc dest : Nat}
    {process : Process World} {regs : RegFile} {args : List (Nat × Operand)} {writes : List (Nat × FullVal)}
    {value : FullVal}
    (row : (target.blocks m)[pc]? = some (jumpRow ⟨dest, args⟩))
    (read : args.mapM (fun (slot, operand) => (operand.read regs).map (slot, ·)) = some writes)
    (rest : ∀ process', Returns (step runtime target) value
      (atRow m dest process' (writes.foldl (fun regs (slot, val) => regs.write slot val) regs))) :
    Returns (step runtime target) value (atRow m pc process regs) := by
  have first := step_at runtime target (atRow m pc process regs) row
  simp only [jumpRow, exec, execTerm, Operand.read, ite_true] at first
  simp only [execEdge, atRow, read, jump, State.withRegs, State.atPc, State.charge] at first
  let forwarded := writes.foldl (fun regs (slot, val) => regs.write slot val) regs
  let charged := charge runtime.sliceReds process.reds 1
  change step runtime target (atRow m pc process regs) =
    (if dest ≤ pc then .next charged.1 (atRow m dest { process with reds := charged.2 } forwarded)
      else .next [] (atRow m dest process forwarded)) at first
  by_cases back : dest ≤ pc
  · rw [ite_eq_left back] at first
    exact .next first (charge_hidden _ _ _) (rest _)
  · rw [ite_eq_right back] at first
    exact .next first rfl (rest process)

private theorem SpliceRows.returns (runtime : Runtime World) {target : Program} {entry : Point}
    {args : List FullVal} {value : FullVal} (checks : SpliceRows target entry value)
    (process : Process World) :
    Returns (step runtime target) value (State.initial entry process args) := by
  obtain ⟨body, tail, localValue, result, enter, move, leave, finish⟩ := checks.rows
  refine jump_returns runtime (writes := []) enter rfl ?_
  intro entered
  refine .next (move_step runtime (state := atRow entry.modAtom body entered (fun slot => args[slot]?)) move) rfl ?_
  refine jump_returns runtime (writes := [(result, value)]) leave ?_ ?_
  · simp [Operand.read, RegFile.write]
  · intro returned
    exact ret_done runtime finish (by simp [RegFile.write])

private theorem Checked.entry {source target : Program} (checks : Checked source target) (call : ExportedCall) :
    call.entry target = call.entry source := by
  simp only [ExportedCall.entry, checks.exports]

theorem Checked.sound {World : Type} (runtime : Runtime World)
    {source target : Program} {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (checks : Checked source target) (lowered : CoreToFullSsa.program core external = some target) :
    ProgramPipelineSound runtime source target where
  exports := fun call => congrArg Option.isSome (checks.entry call)
  signatures := checks.signatures
  atoms := checks.atoms
  finite := by
    intro _ call process t s _ ht hs
    rw [checks.entry call, hs] at ht
    cases Option.some.inj ht
    obtain ⟨value, before, after⟩ := checks.rows call t hs
    rintro visible ⟨trace, ⟨fuel, ran⟩, projection⟩
    have observed := (congrArg eraseRuntimeEvents ran).trans projection
    rcases (after.returns runtime process).trace fuel with empty | returned
    · exact ⟨[], ⟨0, rfl⟩, empty.symm.trans observed⟩
    · obtain ⟨fuel, completed⟩ := (before.returns runtime process).completed
      exact ⟨_, ⟨fuel, rfl⟩, completed.trans (returned.symm.trans observed)⟩
  infinite := by
    intro _ call process t s _ ht hs
    rw [checks.entry call, hs] at ht
    cases Option.some.inj ht
    obtain ⟨_, _, after⟩ := checks.rows call t hs
    intro states events infinite
    exact ((after.returns runtime process).not_infinite states events infinite).elim
  preemption := fun _ _ => ⟨preemption_of_core_lowering lowered runtime⟩

end BeamcProofs.Opt.Extracted.InlineReturn

namespace BeamcProofs.Opt.Extracted.InlineTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn
open Pipeline (replaceFunction)

def Row.CleanupStages {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) : Prop :=
  (0#u32 < row.starts ∧ Nonempty (Cleanup.Execution row.hoisted row.resultFunction)) ∨
    (¬0#u32 < row.starts ∧ row.resultFunction = row.hoisted)

theorem Row.cleanup_stages {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) : row.CleanupStages := by
  rcases row.cleanup with ⟨changed, executed⟩ | unchanged
  · exact .inl ⟨changed, Cleanup.execution executed⟩
  · exact .inr unchanged

/-- Each TCO slot retains the hoist and conditional cleanup phases that ran. -/
inductive StageHistory {initial : opt.OptRun} :
    {last : opt.OptRun} → {index : Usize} → History initial last index → Prop where
  | start : StageHistory History.start
  | step {before : opt.OptRun} {fi nextIndex : Usize} {p : ssa.SsaProgram}
      {facts : opt.facts.Facts} {stats : opt.OptStats}
      {prior : History initial before fi} {inBounds : fi.val < before.p.functions.val.length}
      {run : opt.tco_one before.p before.fx fi before.st = ok (p, facts, stats)}
      {advance : fi + 1#usize = ok nextIndex}
      (earlier : StageHistory prior) (row : Row before.p p fi before.fx facts)
      (cleanup : row.CleanupStages) : StageHistory (History.step prior inBounds run advance)

theorem History.with_stages {initial last : opt.OptRun} {index : Usize}
    (history : History initial last index) : StageHistory history := by
  induction history with
  | start => exact .start
  | step _ inBounds actual advance ih =>
    obtain ⟨row⟩ := row_of_run actual
    exact .step (inBounds := inBounds) (run := actual) (advance := advance) ih row row.cleanup_stages

structure Execution (initial out : opt.OptRun) where
  last : opt.OptRun
  index : Usize
  history : History initial last index
  stages : StageHistory history
  finalProgram : last.p = out.p
  inlinePhase : (opt.skip initial = ok true ∧ out = initial) ∨
    (opt.skip initial = ok false ∧ opt.opt_inline initial = ok initial)

theorem execution_of_run {initial out : opt.OptRun} (keys : CheckedKeys initial)
    (run : opt.opt_inline_tco initial = ok out) : Nonempty (Execution initial out) := by
  obtain ⟨last, index, history, finalProgram⟩ := history_of_run keys run
  refine ⟨⟨last, index, history, history.with_stages, finalProgram, ?_⟩⟩
  unfold opt.opt_inline_tco at run
  obtain ⟨skipped, checked, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases skipped
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨inlined, actual, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    exact .inr ⟨checked, inline_unchanged_of_checked keys actual ▸ actual⟩
  · simp only [ite_true] at run
    exact .inl ⟨checked, (ok_injective run).symm⟩

/-- TCO enters the actual post-inline program. The retained proof records
the reached inline outcome and the TCO rows from the same invocation. -/
structure RecordedExecution (initial out : opt.OptRun) where
  start : opt.OptRun
  last : opt.OptRun
  index : Usize
  inlinePhase : ReachedTco initial start
  history : History start last index
  stages : StageHistory history
  finalProgram : last.p = out.p

theorem recorded_execution_of_run {initial out : opt.OptRun}
    (ran : opt.opt_inline_tco initial = ok out) : Nonempty (RecordedExecution initial out) := by
  obtain ⟨start, last, i, reached, history, final⟩ := recorded_history_of_run ran
  exact ⟨⟨start, last, i, reached, history, history.with_stages, final⟩⟩

/-- Source checks for the function at any slot selected by the TCO sweep. -/
structure TailChecks (p : ssa.SsaProgram) (fi : Usize) : Prop where
  verified : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8
  instructionsFit : ∀ f, p.functions.val[fi.val]? = some f →
    (f.blocks.val.map (fun row => row.instrs.val.length)).sum < 2 ^ 32
  ids : FunctionIds p
  arity : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length
  valuesFit : ∀ f entry, p.functions.val[fi.val]? = some f → f.blocks.val[0]? = some entry →
    f.val_types.val.length + entry.params.val.length ≤ U32.max
  boxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed

structure HoistChecks (p : ssa.SsaProgram) (fi : Usize) (f g : ssa.SsaFunction) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  instructionsFit : (f.blocks.val.map (fun row => row.instrs.val.length)).sum < 2 ^ 32
  unique : Bsm.SsaUniqueDef f
  startTypes : ∀ (b : Nat) (row : ssa.SsaBlock) (j : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
    f.blocks.val[b]? = some row →
    row.instrs.val[j]? = some (.Prim dsts .BsStartMatch args (some fail)) →
    dsts.val[0]? = some res → args.val[0]? = some param →
    f.val_types.val[res.val]? = some .Term ∧ f.val_types.val[param.val]? = some .Term
  nonDefsFit : ∀ (b : Nat) (row : ssa.SsaBlock), f.blocks.val[b]? = some row →
    (row.instrs.val.filter (fun instr => (Bsm.allInstrDests instr).isEmpty)).length + 2 ≤ 2 ^ 31
  room : Bsm.HoistRoom g
  ids : FunctionIds p
  arity : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → a = f.param_types.val.length

structure RowChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) (external : Exports) where
  convertedCode : Program
  hoistedCode : Program
  resultCode : Program
  convertedLowered : CoreToFullSsa.program row.converted external = some convertedCode
  hoistedLowered :
    CoreToFullSsa.program (replaceFunction row.converted fi row.hoisted) external = some hoistedCode
  resultLowered : CoreToFullSsa.program q external = some resultCode
  tail : p ≠ row.converted → TailChecks p fi
  hoist : row.beforeHoist ≠ row.hoisted → HoistChecks row.converted fi row.beforeHoist row.hoisted
  cleanup : row.hoisted ≠ row.resultFunction →
    ∀ phases : Cleanup.Execution row.hoisted row.resultFunction,
      Cleanup.StaticInput (replaceFunction row.converted fi row.hoisted) fi phases external hoistedCode

/-- Static checks refer to a slot the production sweep actually visits and a
row unpacked from that invocation's result. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {before : opt.OptRun} {fi : Usize} {p : ssa.SsaProgram}
    {facts : opt.facts.Facts} {stats : opt.OptStats},
    History initial before fi →
    fi.val < before.p.functions.val.length →
    opt.tco_one before.p before.fx fi before.st = ok (p, facts, stats) →
    ∀ row : Row before.p p fi before.fx facts, Nonempty (RowChecks row external)

/-- Static checks for an accepted literal-return inline splice. -/
structure AcceptedInline (initial start : opt.OptRun) (external : Exports) (source : Program) where
  count : initial.st.inlined < start.st.inlined
  code : Program
  lowered : CoreToFullSsa.program start.p external = some code
  rows : InlineReturn.Checked source code

def RecordedInlineInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {start : opt.OptRun} {source : Program},
    opt.opt_inline initial = ok start → CoreToFullSsa.program initial.p external = some source →
    start.p = initial.p ∨ Nonempty (AcceptedInline initial start external source)

def RecordedTcoInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {start : opt.OptRun}, ReachedTco initial start → StaticInput start external

inductive CheckMode where
  | unchanged
  | recorded

def CheckMode.inlineInput : CheckMode → opt.OptRun → Exports → Prop
  | .unchanged => fun initial _ => CheckedKeys initial
  | .recorded => RecordedInlineInput

def CheckMode.tcoInput : CheckMode → opt.OptRun → Exports → Prop
  | .unchanged => StaticInput
  | .recorded => RecordedTcoInput

theorem CheckedKeys.recorded {initial : opt.OptRun} {external : Exports}
    (keys : CheckedKeys initial) : RecordedInlineInput initial external :=
  fun ran _ => .inl (congrArg opt.OptRun.p (inline_unchanged_of_checked keys ran))

theorem StaticInput.recorded {initial : opt.OptRun} {external : Exports}
    (checked : StaticInput initial external) (keys : CheckedKeys initial) :
    RecordedTcoInput initial external := by
  intro start reached
  have unchanged : start = initial := by
    rcases reached with ⟨_, same⟩ | ⟨_, ran⟩
    · exact same
    · exact inline_unchanged_of_checked keys ran
  subst start
  exact @checked

private theorem same_lowering {contract : ProgramPassContract} {p : ssa.SsaProgram}
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program p external = some target) :
    ProductionOptStage contract source target :=
  .ofIdentity contract (Option.some.inj (before.symm.trans after))

private theorem row_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {external : Exports} {source : Program}
    (row : Row p q fi facts next) (cleanupStages : row.CleanupStages)
    (checks : RowChecks row external)
    (before : CoreToFullSsa.program p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source checks.resultCode := by
  have tail : ProductionOptStage contract source checks.convertedCode := by
    by_cases same : p = row.converted
    · exact same_lowering (same ▸ before) checks.convertedLowered
    · have domain := checks.tail same
      exact .ofNativeTcoVerified row.tco before checks.convertedLowered domain.verified
        domain.instructionsFit domain.ids domain.arity (fun f _ => outside f.mod_atom.val) domain.valuesFit
        (fun f _ selected entry => verified_entry_nodup (domain.verified f selected)
          (domain.instructionsFit f selected) (by rwa [List.head?_eq_getElem?]))
        domain.boxed
  have hoist : ProductionOptStage contract checks.convertedCode checks.hoistedCode := by
    by_cases same : row.beforeHoist = row.hoisted
    · have sameProgram : replaceFunction row.converted fi row.hoisted = row.converted := by
        rw [← same, Cleanup.replace_self row.selected]
      exact same_lowering (sameProgram.symm ▸ checks.convertedLowered) checks.hoistedLowered
    · have domain := checks.hoist same
      exact .ofBsmVerifiedStatic row.selected row.hoist checks.convertedLowered checks.hoistedLowered
        domain.verified domain.instructionsFit domain.unique domain.startTypes domain.nonDefsFit
        domain.room domain.ids domain.arity (outside row.beforeHoist.mod_atom.val)
  have cleanup : ProductionOptStage contract checks.hoistedCode checks.resultCode := by
    by_cases same : row.hoisted = row.resultFunction
    · have sameProgram := row.output.trans (congrArg (replaceFunction row.converted fi) same.symm)
      exact same_lowering checks.hoistedLowered (sameProgram ▸ checks.resultLowered)
    · rcases cleanupStages with ⟨_, ⟨phases⟩⟩ | ⟨_, notRun⟩
      · refine .ofCleanupExecution phases (Cleanup.replace_selected row.selected _) checks.hoistedLowered
          ?_ outside (checks.cleanup same phases)
        rw [Cleanup.replace_twice, ← row.output]
        exact checks.resultLowered
      · exact (same notRun.symm).elim
  exact ⟨fun runtime valid => (tail.sound runtime valid).trans
    ((hoist.sound runtime valid).trans (cleanup.sound runtime valid))⟩

theorem stage_history_sound {contract : ProgramPassContract}
    {initial last : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    {history : History initial last fi} (stages : StageHistory history)
    (before : CoreToFullSsa.program initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program last.p external = some code ∧ ProductionOptStage contract source code := by
  induction stages with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | @step _ _ _ _ _ _ prior inBounds actual _ _ row cleanup ih =>
    obtain ⟨middle, lowered, earlier⟩ := ih
    obtain ⟨checks⟩ := checked prior inBounds actual row
    have next := row_stage (contract := contract) row cleanup checks lowered outside
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (next.sound runtime valid)⟩⟩

theorem history_stage {contract : ProgramPassContract}
    {initial last : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    (history : History initial last fi)
    (before : CoreToFullSsa.program initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program last.p external = some code ∧ ProductionOptStage contract source code :=
  stage_history_sound history.with_stages before outside checked

end BeamcProofs.Opt.Extracted.InlineTco

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

theorem ProductionOptStage.ofInlineTcoExecution {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (execution : InlineTco.Execution initial out)
    (before : CoreToFullSsa.program initial.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : InlineTco.StaticInput initial external) :
    ProductionOptStage contract source target := by
  obtain ⟨_, lowered, stage⟩ :=
    InlineTco.stage_history_sound (contract := contract) execution.stages before outside checked
  rw [execution.finalProgram, after] at lowered
  cases Option.some.inj lowered
  exact stage

/-- Compose the checked inline result with the recorded TCO sweep. -/
theorem ProductionOptStage.ofRecordedInlineTcoExecution {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (execution : InlineTco.RecordedExecution initial out)
    (before : CoreToFullSsa.program initial.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (inlineChecks : InlineTco.RecordedInlineInput initial external)
    (tcoChecks : InlineTco.RecordedTcoInput initial external) :
    ProductionOptStage contract source target := by
  have phase : ∃ middle, CoreToFullSsa.program execution.start.p external = some middle ∧
      ProductionOptStage contract source middle := by
    rcases execution.inlinePhase with ⟨_, same⟩ | ⟨_, ran⟩
    · exact ⟨source, same.symm ▸ before, .ofIdentity contract rfl⟩
    · rcases inlineChecks ran before with same | accepted
      · exact ⟨source, same.symm ▸ before, .ofIdentity contract rfl⟩
      · obtain ⟨accepted⟩ := accepted
        exact ⟨accepted.code, accepted.lowered, ⟨fun runtime _ => accepted.rows.sound runtime accepted.lowered⟩⟩
  obtain ⟨middle, lowered, inlined⟩ := phase
  obtain ⟨_, finished, tco⟩ := InlineTco.stage_history_sound (contract := contract) execution.stages
    lowered outside (tcoChecks execution.inlinePhase)
  rw [execution.finalProgram, after] at finished
  cases Option.some.inj finished
  exact ⟨fun runtime valid => (inlined.sound runtime valid).trans (tco.sound runtime valid)⟩

/-- Certify the combined driver when the inline sweep accepts no edits.
The production loop may rewrite any number of functions via TCO, BSM hoisting
and conditional cleanup. Its epilogue changes only optimizer metadata. -/
theorem ProductionOptStage.ofOptInlineTcoStatic {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (run : opt.opt_inline_tco initial = ok out)
    (keys : InlineTco.CheckedKeys initial)
    (before : CoreToFullSsa.program initial.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : InlineTco.StaticInput initial external) :
    ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := InlineTco.execution_of_run keys run
  exact .ofInlineTcoExecution execution before after outside checked

end BeamcProofs.Opt.FullPassSound
