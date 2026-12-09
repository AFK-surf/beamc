import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.FinishRematConsts

open BeamcProofs.Spec FullMachine FullSsa FullPassSound

private def isFloat : FullVal → Bool
  | .floatBits _ => true
  | _ => false

/-- Symbolic register contents in a literal and branch region. Argument
indices are bounded by the export arity. -/
inductive Value (arity : Nat) where
  | argument (slot : Fin arity)
  | literal (value : FullVal)
  | floatTest (input : Value arity)
  | tuple (elements : List (Value arity))

private def Value.eval (args : Fin arity → FullVal) : Value arity → FullVal
  | .argument slot => args slot
  | .literal value => value
  | .floatTest input => .bool (isFloat (input.eval args))
  | .tuple elements => .tuple (elements.map (Value.eval args))

/-- Result expression shared by the original and rematerialized lowering.
The tree records the branching decisions without recording instruction PCs. -/
inductive Outcome (arity : Nat) where
  | returned (value : Value arity)
  | branch (value : Value arity) (yes no : Outcome arity)

private def Outcome.eval (args : Fin arity → FullVal) : Outcome arity → FullVal
  | .returned value => value.eval args
  | .branch value yes no =>
    if isFloat (value.eval args) then yes.eval args else no.eval args

abbrev Registers (arity : Nat) := Nat → Option (Value arity)

def initialRegs (arity : Nat) : Registers arity :=
  fun slot => if inside : slot < arity then some (.argument ⟨slot, inside⟩) else none

def bindReg (regs : Registers arity) (slot : Nat) (value : Value arity) : Registers arity :=
  fun queried => if slot = queried then some value else regs queried

def readOperand (regs : Registers arity) : Operand → Option (Value arity)
  | .param 0 => none
  | .param (slot + 1) => regs slot
  | .constant value => some (.literal value)

def readEdge (regs : Registers arity) (edge : Edge) : Option (List (Nat × Value arity)) :=
  edge.arguments.mapM fun (slot, operand) => (readOperand regs operand).map (slot, ·)

def bindEdge (regs : Registers arity) (bindings : List (Nat × Value arity)) : Registers arity :=
  bindings.foldl (fun current (slot, value) => bindReg current slot value) regs

/-- Static derivation for literal moves, float conversions and tests, tuples
and projections, forward conditional edges, and single-value returns.
Each premise checks one lowered row or a symbolic register read. -/
inductive Code (program : Program) (moduleId arity : Nat) :
    Nat → Registers arity → Outcome arity → Prop where
  | literal {pc regs outcome slot value}
      (row : (program.blocks moduleId)[pc]? = some (.prim ⟨.move, [.constant value], [slot], none⟩))
      (rest : Code program moduleId arity (pc + 1) (bindReg regs slot (.literal value)) outcome) :
      Code program moduleId arity pc regs outcome
  | floatBox {pc regs outcome slot operand bits}
      (row : (program.blocks moduleId)[pc]? = some (.prim ⟨.floatBox, [operand], [slot], none⟩))
      (read : readOperand regs operand = some (.literal (.f64 bits)))
      (rest : Code program moduleId arity (pc + 1) (bindReg regs slot (.literal (.floatBits bits))) outcome) :
      Code program moduleId arity pc regs outcome
  | floatUnbox {pc regs outcome slot operand bits fail}
      (row : (program.blocks moduleId)[pc]? = some (.prim ⟨.floatUnbox, [operand], [slot], fail⟩))
      (read : readOperand regs operand = some (.literal (.floatBits bits)))
      (rest : Code program moduleId arity (pc + 1) (bindReg regs slot (.literal (.f64 bits))) outcome) :
      Code program moduleId arity pc regs outcome
  | floatTest {pc regs outcome slot operand value}
      (row : (program.blocks moduleId)[pc]? = some (.prim ⟨.isFloat, [operand], [slot], none⟩))
      (read : readOperand regs operand = some value)
      (rest : Code program moduleId arity (pc + 1) (bindReg regs slot (.floatTest value)) outcome) :
      Code program moduleId arity pc regs outcome
  | makeTuple {pc regs outcome slot operands elements}
      (row : (program.blocks moduleId)[pc]? = some (.prim ⟨.makeTuple, operands, [slot], none⟩))
      (read : operands.mapM (readOperand regs) = some elements)
      (rest : Code program moduleId arity (pc + 1) (bindReg regs slot (.tuple elements)) outcome) :
      Code program moduleId arity pc regs outcome
  | tupleGet {pc regs outcome slot operand index elements value}
      (row : (program.blocks moduleId)[pc]? = some (.prim ⟨.tupleGet index, [operand], [slot], none⟩))
      (read : readOperand regs operand = some (.tuple elements))
      (selected : elements[index]? = some value)
      (rest : Code program moduleId arity (pc + 1) (bindReg regs slot value) outcome) :
      Code program moduleId arity pc regs outcome
  | branchEdges {pc regs condition value yes no yesEdge noEdge yesBindings noBindings}
      (row : (program.blocks moduleId)[pc]? =
        some (.control (.condBr condition yesEdge noEdge)))
      (read : readOperand regs condition = some (.floatTest value))
      (forwardYes : pc < yesEdge.target) (forwardNo : pc < noEdge.target)
      (readYes : readEdge regs yesEdge = some yesBindings)
      (readNo : readEdge regs noEdge = some noBindings)
      (yesCode : Code program moduleId arity yesEdge.target (bindEdge regs yesBindings) yes)
      (noCode : Code program moduleId arity noEdge.target (bindEdge regs noBindings) no) :
      Code program moduleId arity pc regs (.branch value yes no)
  | returned {pc regs operand value}
      (row : (program.blocks moduleId)[pc]? = some (.control (.retMany [operand])))
      (read : readOperand regs operand = some value) :
      Code program moduleId arity pc regs (.returned value)

theorem Code.branch {program : Program} {moduleId arity pc yesPc noPc : Nat}
    {regs : Registers arity} {condition : Operand} {value : Value arity} {yes no : Outcome arity}
    (row : (program.blocks moduleId)[pc]? =
      some (.control (.condBr condition ⟨yesPc, []⟩ ⟨noPc, []⟩)))
    (read : readOperand regs condition = some (.floatTest value))
    (forwardYes : pc < yesPc) (forwardNo : pc < noPc)
    (yesCode : Code program moduleId arity yesPc regs yes)
    (noCode : Code program moduleId arity noPc regs no) :
    Code program moduleId arity pc regs (.branch value yes no) :=
  .branchEdges row read forwardYes forwardNo rfl rfl yesCode noCode

private def install (args : Fin arity → FullVal) (regs : Registers arity) : RegFile :=
  fun slot => (regs slot).map (Value.eval args)

private theorem install_initial (args : List FullVal) :
    install (fun i : Fin args.length => args[i.val]) (initialRegs args.length) =
      fun slot => args[slot]? := by
  funext slot
  unfold install initialRegs
  split
  · rename_i inside
    simpa only [Option.map_some, Value.eval] using (List.getElem?_eq_getElem inside).symm
  · rename_i outside
    simp [Option.map, List.getElem?_eq_none (Nat.le_of_not_gt outside)]

private theorem install_bind (args : Fin arity → FullVal) (regs : Registers arity)
    (slot : Nat) (value : Value arity) :
    install args (bindReg regs slot value) = (install args regs).write slot (value.eval args) := by
  funext queried
  by_cases eq : slot = queried <;> simp [install, bindReg, RegFile.write, eq]

private theorem install_read (args : Fin arity → FullVal) {regs : Registers arity}
    {operand : Operand} {value : Value arity} (read : readOperand regs operand = some value) :
    operand.read (install args regs) = some (value.eval args) := by
  cases operand with
  | constant constant =>
    cases Option.some.inj read
    simp only [Operand.read, Value.eval]
  | param slot =>
    cases slot with
    | zero => cases read
    | succ slot => simp only [Operand.read, install, show regs slot = some value from read, Option.map_some]

private theorem install_read_all (args : Fin arity → FullVal) {regs : Registers arity}
    {operands : List Operand} {values : List (Value arity)}
    (read : operands.mapM (readOperand regs) = some values) :
    operands.mapM (Operand.read (install args regs)) = some (values.map (Value.eval args)) := by
  induction operands generalizing values with
  | nil => cases Option.some.inj read; rfl
  | cons operand rest ih =>
    cases head : readOperand regs operand with
    | none => simp [List.mapM_cons, head] at read
    | some value =>
      cases tail : rest.mapM (readOperand regs) with
      | none => simp [List.mapM_cons, head, tail] at read
      | some remaining =>
        simp only [List.mapM_cons, head, tail, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at read
        subst values
        simp [List.mapM_cons, install_read args head, ih tail]

private def evalBinding (args : Fin arity → FullVal) (binding : Nat × Value arity) : Nat × FullVal :=
  (binding.1, binding.2.eval args)

private theorem install_edge (args : Fin arity → FullVal) {regs : Registers arity} {edge : Edge}
    {bindings : List (Nat × Value arity)} (read : readEdge regs edge = some bindings) :
    edge.arguments.mapM (fun (slot, operand) => (operand.read (install args regs)).map (slot, ·)) =
      some (bindings.map (evalBinding args)) := by
  unfold readEdge at read
  generalize edge.arguments = arguments at read ⊢
  induction arguments generalizing bindings with
  | nil => cases Option.some.inj read; rfl
  | cons binding rest ih =>
    obtain ⟨slot, operand⟩ := binding
    cases head : readOperand regs operand with
    | none => simp [List.mapM_cons, head] at read
    | some value =>
      cases tail : rest.mapM (fun (slot, operand) => (readOperand regs operand).map (slot, ·)) with
      | none => simp [List.mapM_cons, head, tail] at read
      | some remaining =>
        simp only [List.mapM_cons, head, tail, Option.map_some, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq] at read
        subst bindings
        simp [List.mapM_cons, install_read args head, ih tail, evalBinding]

private theorem install_bind_edge (args : Fin arity → FullVal) (regs : Registers arity)
    (bindings : List (Nat × Value arity)) :
    install args (bindEdge regs bindings) =
      (bindings.map (evalBinding args)).foldl (fun current (slot, value) => current.write slot value)
        (install args regs) := by
  induction bindings generalizing regs with
  | nil => rfl
  | cons binding rest ih =>
    obtain ⟨slot, value⟩ := binding
    change install args (bindEdge (bindReg regs slot value) rest) =
      (rest.map (evalBinding args)).foldl (fun current (slot, value) => current.write slot value)
        ((install args regs).write slot (Value.eval args value))
    rw [← install_bind, ih]

/-- A finite instruction path with silent internal steps and a precise return. -/
private inductive Returns (run : State World → TracedStep (State World)) (value : FullVal) :
    State World → Prop where
  | done {s} (endStep : run s = .done [.evReturn value] (.returned value)) : Returns run value s
  | next {s t} (step : run s = .next [] t) (rest : Returns run value t) : Returns run value s

private theorem Returns.trace {run : State World → TracedStep (State World)} {value : FullVal}
    {start : State World} (returns : Returns run value start) (fuel : Nat) :
    (TracedStep.run run fuel start).1 = [] ∨ (TracedStep.run run fuel start).1 = [.evReturn value] := by
  induction returns generalizing fuel with
  | done final => cases fuel <;> simp [TracedStep.run, final]
  | next step _ ih =>
    cases fuel with
    | zero => exact .inl rfl
    | succ fuel => simpa only [TracedStep.run, step, List.nil_append] using ih fuel

private theorem Returns.completed {run : State World → TracedStep (State World)} {value : FullVal}
    {start : State World} (returns : Returns run value start) :
    ∃ fuel, TracedStep.run run fuel start = ([.evReturn value], some (.inl (.returned value))) := by
  induction returns with
  | done final => exact ⟨1, by simp [TracedStep.run, final]⟩
  | next step _ ih =>
    obtain ⟨fuel, done⟩ := ih
    exact ⟨fuel + 1, by simp only [TracedStep.run, step, done, List.nil_append]⟩

private theorem Returns.not_infinite {run : State World → TracedStep (State World)} {value : FullVal}
    {start : State World} (returns : Returns run value start) (states : Nat → State World)
    (events : Nat → Trace) (infinite : InfiniteRun run start states events) : False := by
  induction returns generalizing states events with
  | done final =>
    have first := infinite.2 0
    rw [infinite.1, final] at first
    cases first
  | next step _ ih =>
    have first := infinite.2 0
    rw [infinite.1, step] at first
    injection first with _ landed
    exact ih (fun i => states (i + 1)) (fun i => events (i + 1))
      ⟨landed.symm, fun i => infinite.2 (i + 1)⟩

private def atRow (moduleId pc : Nat) (process : Process World) (regs : RegFile) : State World :=
  ⟨⟨⟨moduleId, pc⟩, regs, [], none⟩, [], process⟩

private theorem Code.returns {program : Program} {moduleId arity pc : Nat}
    {regs : Registers arity} {outcome : Outcome arity} (rows : Code program moduleId arity pc regs outcome)
    (runtime : Runtime World) (process : Process World) (args : Fin arity → FullVal) :
    Returns (step runtime program) (outcome.eval args) (atRow moduleId pc process (install args regs)) := by
  induction rows with
  | @literal pc regs outcome slot value row rest ih =>
    refine .next (t := atRow moduleId (pc + 1) process (install args (bindReg regs slot (.literal value)))) ?_ ih
    simp [step, atRow, State.currentModule, row, exec, execPrim, Operand.read, Prim.eval, bindResults,
      State.advance, State.atPc, State.withRegs, install_bind, Value.eval]
  | @floatBox pc regs outcome slot operand bits row read rest ih =>
    refine .next (t := atRow moduleId (pc + 1) process
      (install args (bindReg regs slot (.literal (.floatBits bits))))) ?_ ih
    simp [step, atRow, State.currentModule, row, exec, execPrim, install_read args read, Prim.eval,
      bindResults, State.advance, State.atPc, State.withRegs, install_bind, Value.eval]
  | @floatUnbox pc regs outcome slot operand bits fail row read rest ih =>
    refine .next (t := atRow moduleId (pc + 1) process
      (install args (bindReg regs slot (.literal (.f64 bits))))) ?_ ih
    simp [step, atRow, State.currentModule, row, exec, execPrim, install_read args read, Prim.eval,
      bindResults, State.advance, State.atPc, State.withRegs, install_bind, Value.eval]
  | @floatTest pc regs outcome slot operand value row read rest ih =>
    refine .next (t := atRow moduleId (pc + 1) process (install args (bindReg regs slot (.floatTest value)))) ?_ ih
    have computed : Prim.eval runtime moduleId process .isFloat [value.eval args] =
        .values [.bool (isFloat (value.eval args))] process := by
      cases value.eval args <;> rfl
    simp [step, atRow, State.currentModule, row, exec, execPrim, install_read args read, computed, bindResults,
      State.advance, State.atPc, State.withRegs, install_bind, Value.eval]
  | @makeTuple pc regs outcome slot operands elements row read rest ih =>
    refine .next (t := atRow moduleId (pc + 1) process
      (install args (bindReg regs slot (.tuple elements)))) ?_ ih
    simp [step, atRow, State.currentModule, row, exec, execPrim, install_read_all args read, Prim.eval,
      bindResults, State.advance, State.atPc, State.withRegs, install_bind, Value.eval]
  | @tupleGet pc regs outcome slot operand index elements value row read selected rest ih =>
    refine .next (t := atRow moduleId (pc + 1) process (install args (bindReg regs slot value))) ?_ ih
    simp [step, atRow, State.currentModule, row, exec, execPrim, install_read args read, Prim.eval,
      List.getElem?_map, selected, bindResults, State.advance, State.atPc, State.withRegs, install_bind, Value.eval]
  | @branchEdges pc regs condition value yes no yesEdge noEdge yesBindings noBindings
      row read forwardYes forwardNo readYes readNo yesCode noCode yesRun noRun =>
    have test := install_read args read
    simp only [Value.eval] at test
    cases h : isFloat (value.eval args)
    · refine .next (t := atRow moduleId noEdge.target process (install args (bindEdge regs noBindings))) ?_ ?_
      · simp [step, atRow, State.currentModule, row, exec, execTerm, test, h, execEdge, jump,
          install_edge args readNo, Nat.not_le_of_lt forwardNo, State.withRegs, State.atPc, install_bind_edge]
      · simpa only [Outcome.eval, h, Bool.false_eq_true, ite_false] using noRun
    · refine .next (t := atRow moduleId yesEdge.target process (install args (bindEdge regs yesBindings))) ?_ ?_
      · simp [step, atRow, State.currentModule, row, exec, execTerm, test, h, execEdge, jump,
          install_edge args readYes, Nat.not_le_of_lt forwardYes, State.withRegs, State.atPc, install_bind_edge]
      · simpa only [Outcome.eval, h, ite_true] using yesRun
  | returned row read =>
    refine .done ?_
    simp [step, atRow, State.currentModule, row, exec, execTerm, install_read args read, returnValues,
      Outcome.eval]

private theorem Code.entry_returns {program : Program} {point : Point} {args : List FullVal}
    {outcome : Outcome args.length} (rows : Code program point.modAtom args.length point.pc
      (initialRegs args.length) outcome) (runtime : Runtime World) (process : Process World) :
    Returns (step runtime program) (outcome.eval (fun i => args[i.val]))
      (State.initial point process args) := by
  have returns := rows.returns runtime process (fun i => args[i.val])
  rw [install_initial args] at returns
  cases point
  exact returns

/-- Both exact lowerings admit the same symbolic return expression at
each resolved export. No obligations mention a runtime or reachable state. -/
structure Checked (source target : Program) : Prop where
  exports : target.exports = source.exports
  signatures : funSignatures target.funs = funSignatures source.funs
  atoms : target.atomTable = source.atomTable
  rows : ∀ call : ExportedCall, ∀ entry, call.entry source = some entry →
    ∃ outcome,
      Code source entry.modAtom call.args.length entry.pc (initialRegs call.args.length) outcome ∧
      Code target entry.modAtom call.args.length entry.pc (initialRegs call.args.length) outcome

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
    obtain ⟨outcome, before, after⟩ := checks.rows call t hs
    apply ObservableTraceRefines.of_traceRefines
    rintro trace ⟨fuel, ran⟩
    rcases (after.entry_returns runtime process).trace fuel with empty | returned
    · exact ⟨0, empty.symm.trans ran⟩
    · obtain ⟨fuel, exactReturn⟩ := (before.entry_returns runtime process).completed
      exact ⟨fuel, (congrArg Prod.fst exactReturn).trans (returned.symm.trans ran)⟩
  infinite := by
    intro _ call process t s _ ht hs
    rw [checks.entry call, hs] at ht
    cases Option.some.inj ht
    obtain ⟨outcome, _, after⟩ := checks.rows call t hs
    intro states events infinite
    exact ((after.entry_returns runtime process).not_infinite states events infinite).elim
  preemption := fun _ _ => ⟨preemption_of_core_lowering lowered runtime⟩

end BeamcProofs.Opt.Extracted.FinishRematConsts
