import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open Sim.BeamToSsa.FullTrace (schedulerObs)
open Aeneas Aeneas.Std
open BeamcCore.Opt
open Extracted

def ReferenceBlock : Block → Prop
  | .control (.condBr ..) | .control (.checkReductions ..)
  | .control (.callDirect ..) | .control (.callWorker ..) | .control (.callImport ..)
  | .control (.callClosure ..) | .control (.callApply ..)
  | .control (.ret ..) | .control (.retMany ..) | .prim _ => True
  | _ => False

open Lean Elab Tactic in
local elab "simplifyBridge" helper:ident h:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))
  evalTactic (← `(tactic| simp only [$decl:ident] at $h:ident))

local elab "referenceBridge%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev directCallImpl := referenceBridge% directCall

private theorem bridge_bind_success (p : Option α) (next : α → Option β) (result : β) :
    (do let value ← p; next value : Option β) = some result ↔
      ∃ value, p = some value ∧ next value = some result := by
  cases p <;> simp

private theorem bridge_direct_call_shape {caller : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {id : ssa.FuncId} {args : List ssa.ValId}
    {mode : CallMode} {actual : Term}
    (lowered : directCallImpl caller entry link id args mode = some actual) :
    ReferenceBlock (.control actual) := by
  change (referenceBridge% directCall) caller entry link id args mode = some actual at lowered
  simplifyBridge directCall lowered
  repeat' first
    | contradiction
    | rw [bridge_bind_success] at lowered
      obtain ⟨_, _, lowered⟩ := lowered
    | split at lowered
    | have equality := Option.some.inj lowered
      cases equality
      trivial

private theorem bridge_instruction_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {source : ssa.SsaInstr} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry source link = some actual) :
    ReferenceBlock actual := by
  cases source
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  all_goals simp only [CoreToFullSsa.instr] at lowered
  all_goals
    repeat' first
      | contradiction
      | rw [bridge_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | rw [Option.map_eq_some_iff] at lowered
        obtain ⟨_, lowered, rfl⟩ := lowered
        first | exact bridge_direct_call_shape lowered | exact True.intro
      | simplifyBridge arith lowered
      | simplifyBridge divide lowered
      | split at lowered
      | have equal := Option.some.inj lowered
        cases equal
        exact True.intro

private theorem bridge_terminator_shape {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {source : ssa.SsaTerm} {actual : Term}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual) :
    ReferenceBlock (.control actual) := by
  cases source
  all_goals simp only [CoreToFullSsa.term] at lowered
  all_goals
    repeat' first
      | contradiction
      | exact bridge_direct_call_shape lowered
      | rw [bridge_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | rw [Option.map_eq_some_iff] at lowered
        obtain ⟨_, _, rfl⟩ := lowered
        exact True.intro
      | split at lowered
      | have equal := Option.some.inj lowered
        cases equal
        exact True.intro

theorem reference_code_shape {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m pc : Nat} {actual : Block}
    (run : CoreToFullSsa.program core externals = some program)
    (read : (program.blocks m)[pc]? = some actual) :
    ReferenceBlock actual := by
  obtain ⟨f, base, code, _, _, _, _, _, _, saved⟩ := linked_reference_pc_origin run read
  obtain ⟨_, _, _, _, _, _, instruction | terminator⟩ :=
    lowered_function_position code.entryRead code.lowered saved
  · obtain ⟨_, _, lowered⟩ := instruction
    exact bridge_instruction_shape lowered
  · obtain ⟨_, _, rfl, lowered⟩ := terminator
    exact bridge_terminator_shape lowered

/-- Well-formed execution through the reference bridge starts with empty
handler stacks and never installs a synthetic exception continuation. -/
def NoReferenceHandlers (state : State World) : Prop :=
  state.frame.handlers = [] ∧ ∀ frame ∈ state.stack, frame.frame.handlers = []

theorem unwind_empty_handlers (process : Process World) (exception : Exception)
    {frame : Frame} {stack : List Continuation}
    (empty : frame.handlers = [])
    (saved : ∀ continuation ∈ stack, continuation.frame.handlers = []) :
    FullMachine.unwind process exception frame stack = .done [.evExit exception] (.exited exception) := by
  induction stack generalizing frame with
  | nil => simp [FullMachine.unwind, empty]
  | cons before rest ih =>
    simp only [FullMachine.unwind, empty]
    exact ih (saved before List.mem_cons_self) (fun continuation member =>
      saved continuation (List.mem_cons_of_mem _ member))

private theorem NoReferenceHandlers.raise {state : State World} (empty : NoReferenceHandlers state)
    (exception : Exception) : state.raise exception = .done [.evExit exception] (.exited exception) :=
  unwind_empty_handlers state.process exception empty.1 empty.2

private theorem NoReferenceHandlers.withRegs {state : State World} (valid : NoReferenceHandlers state)
    (regs : RegFile) : NoReferenceHandlers (state.withRegs regs) := valid

private theorem NoReferenceHandlers.atPc {state : State World} (valid : NoReferenceHandlers state)
    (pc : Nat) : NoReferenceHandlers (state.atPc pc) := valid

private theorem NoReferenceHandlers.withProcess {state : State World} (valid : NoReferenceHandlers state)
    (process : Process World) : NoReferenceHandlers { state with process } := valid


private def EmptyHandlersResult : TracedStep (State World) → Prop
  | .next _ state | .blocked _ state => NoReferenceHandlers state
  | .done .. | .stuck => True

private theorem EmptyHandlersResult.prepend {step : TracedStep (State World)}
    (same : EmptyHandlersResult step) (trace : Trace) :
    EmptyHandlersResult (step.prepend trace) := by
  cases step <;> exact same

private theorem NoReferenceHandlers.advance {state : State World} (valid : NoReferenceHandlers state) :
    NoReferenceHandlers state.advance := valid

private theorem NoReferenceHandlers.charge {state : State World} (valid : NoReferenceHandlers state)
    (runtime : Runtime World) (cost : Nat) :
    NoReferenceHandlers (state.charge runtime cost).2 := valid

private theorem NoReferenceHandlers.jump {state : State World} (valid : NoReferenceHandlers state)
    (runtime : Runtime World) (pc : Nat) :
    EmptyHandlersResult (FullMachine.jump runtime state pc) := by
  unfold FullMachine.jump
  split
  · exact (valid.charge runtime 1).atPc pc
  · exact valid.atPc pc

private theorem NoReferenceHandlers.edge {state : State World} (valid : NoReferenceHandlers state)
    (runtime : Runtime World) (edge : Edge) :
    EmptyHandlersResult (execEdge runtime state edge) := by
  unfold execEdge
  split
  · trivial
  · exact (valid.withRegs _).jump runtime edge.target

private theorem NoReferenceHandlers.returnValues {state : State World}
    (valid : NoReferenceHandlers state) (values : List FullVal) :
    EmptyHandlersResult (FullMachine.returnValues state values) := by
  cases frameAt : state.stack with
  | nil =>
    simp only [FullMachine.returnValues, frameAt]
    split <;> trivial
  | cons caller rest =>
    simp only [FullMachine.returnValues, frameAt]
    split
    · refine ⟨valid.2 caller ?_, fun k member => valid.2 k ?_⟩
      · rw [frameAt]; exact List.mem_cons_self
      · rw [frameAt]; exact List.mem_cons_of_mem _ member
    · trivial

private theorem NoReferenceHandlers.enterCall {state : State World} (valid : NoReferenceHandlers state)
    (point : Point) (args : List FullVal) (mode : CallMode) :
    EmptyHandlersResult (FullMachine.enterCall state point args mode) := by
  cases mode
  case tail => exact ⟨rfl, valid.2⟩
  all_goals
    refine ⟨rfl, ?_⟩
    intro k member
    rcases List.mem_cons.mp member with rfl | tail
    · exact valid.1
    · exact valid.2 k tail

local elab "machineHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev returnCallImpl := machineHelper% returnCall

private theorem NoReferenceHandlers.returnCall {state : State World} (valid : NoReferenceHandlers state)
    (mode : CallMode) (value : FullVal) :
    EmptyHandlersResult (returnCallImpl state mode value) := by
  cases mode with
  | tail => exact valid.returnValues [value]
  | keep dst => exact valid.advance.withRegs _
  | keepMany dsts =>
    cases dsts with
    | nil => trivial
    | cons dst rest =>
      cases rest with
      | nil => exact valid.advance.withRegs _
      | cons _ _ => trivial

private theorem NoReferenceHandlers.raiseResult {state : State World} (valid : NoReferenceHandlers state)
    (exception : Exception) : EmptyHandlersResult (state.raise exception) := by
  rw [valid.raise exception]
  trivial

private theorem NoReferenceHandlers.invoke {state : State World} (valid : NoReferenceHandlers state)
    (runtime : Runtime World) (exports : Exports) (modAtom funAtom : Nat)
    (args : List FullVal) (mode : CallMode) :
    EmptyHandlersResult (invokeExport runtime exports state modAtom funAtom args mode) := by
  unfold invokeExport
  split
  · exact valid.enterCall _ _ _
  · rename_i called
    cases atBif : runtime.callBif state.process state.currentModule modAtom funAtom args with
    | mk outcome rest =>
      cases rest with
      | mk process event =>
        cases outcome
        · exact ((valid.withProcess process).returnCall _ _).prepend _
        · exact ((valid.withProcess process).raiseResult _).prepend _
  · exact valid.raiseResult _

private theorem NoReferenceHandlers.callFun {state : State World} (valid : NoReferenceHandlers state)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (closure : FullVal) (args : List FullVal) (mode : CallMode) :
    EmptyHandlersResult (FullMachine.callFun runtime exports funs state closure args mode) := by
  unfold FullMachine.callFun
  apply EmptyHandlersResult.prepend
  have next := valid.charge runtime 1
  repeat' first
    | exact next.enterCall _ _ _
    | exact next.raiseResult _
    | exact next.invoke _ _ _ _ _ _
    | apply EmptyHandlersResult.prepend
    | exact True.intro
    | split

private theorem NoReferenceHandlers.callApply {state : State World} (valid : NoReferenceHandlers state)
    (runtime : Runtime World) (exports : Exports) (modName funName : FullVal)
    (args : List FullVal) (mode : CallMode) :
    EmptyHandlersResult (FullMachine.apply runtime exports state modName funName args mode) := by
  unfold FullMachine.apply
  apply EmptyHandlersResult.prepend
  have next := valid.charge runtime 1
  split
  · exact (next.invoke _ _ _ _ _ _).prepend _
  · exact next.raiseResult _

private theorem NoReferenceHandlers.primitive {state : State World}
    (valid : NoReferenceHandlers state) (runtime : Runtime World) (block : PrimBlock) :
    EmptyHandlersResult (execPrim runtime state block) := by
  unfold execPrim
  repeat' first
    | exact (valid.withProcess _).advance.withRegs _
    | exact (valid.withProcess _).raiseResult _
    | exact (valid.withProcess _).jump _ _
    | apply EmptyHandlersResult.prepend
    | exact True.intro
    | dsimp (config := {failIfUnchanged := true}) only
    | split

private theorem NoReferenceHandlers.execute {state : State World}
    (valid : NoReferenceHandlers state) (runtime : Runtime World) (program : Program)
    {block : Block} (fits : ReferenceBlock block) :
    EmptyHandlersResult (exec runtime program state block) := by
  cases block with
  | prim p => exact valid.primitive runtime p
  | control t =>
    cases t
    case callApply modOperand funOperand args mode =>
      simp only [exec, execTerm]
      split
      · exact valid.callApply runtime program.exports _ _ _ mode
      · trivial
    all_goals
      first | exact False.elim fits | simp only [exec, execTerm]
    all_goals
      repeat' first
        | exact valid.edge _ _
        | exact valid.returnValues _
        | exact (valid.charge _ _).advance
        | exact (valid.charge _ _).invoke _ _ _ _ _ _
        | exact valid.callFun _ _ _ _ _ _
        | exact True.intro
        | unfold FullMachine.returnValue
        | unfold FullMachine.callLocal FullMachine.callExt
        | apply EmptyHandlersResult.prepend
        | exact (valid.charge _ _).enterCall _ _ _
        | split

theorem empty_reference_handlers {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {runtime : Runtime World} {state : State World}
    (run : CoreToFullSsa.program core externals = some program)
    (reached : ProgramReachable runtime program state) :
    NoReferenceHandlers state := by
  have closed (before : State World) (valid : NoReferenceHandlers before) :
      EmptyHandlersResult (FullSsa.step runtime program before) := by
    unfold FullSsa.step
    split
    · trivial
    · rename_i block found
      exact valid.execute runtime program (reference_code_shape run found)
  induction reached with
  | entry call process point _ _ => exact ⟨rfl, by simp [State.initial]⟩
  | next _ taken ih => simpa only [taken, EmptyHandlersResult] using closed _ ih
  | blocked _ taken ih => simpa only [taken, EmptyHandlersResult] using closed _ ih


local elab "primitiveHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullPrim
  let decl := Lean.mkPrivateNameCore moduleName ((`BeamcProofs.Spec).append helper.getId)
  Lean.mkConstWithLevelParams decl

open Lean Elab Tactic in
local elab "simplifyPrimitive" "[" helpers:ident,* "]" : tactic => do
  let decls := helpers.getElems.map fun helper => mkIdent
    (Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim ((`BeamcProofs.Spec).append helper.getId))
  evalTactic (← `(tactic| simp (config := {failIfUnchanged := false}) only [$[$decls:ident],*]))

private abbrev mapPutManyImpl := primitiveHelper% mapPutMany

private def KeepsReductions (reds : Nat) : PrimOutcome World → Prop
  | .malformed => True
  | .values _ process _ | .failed _ process _ => process.reds = reds


private theorem map_put_keeps_reductions (exact : Bool) (process : Process World)
    (entries : List (FullVal × FullVal)) (args : List FullVal) :
    KeepsReductions process.reds (mapPutManyImpl exact process entries args) := by
  cases args with
  | nil => rfl
  | cons key tail =>
    cases tail with
    | nil => exact True.intro
    | cons value rest =>
      simplifyPrimitive [mapPutMany]
      split
      · rfl
      · exact map_put_keeps_reductions exact process _ rest
termination_by args.length

set_option maxHeartbeats 1200000 in
/-- Primitive operations can change the heap, mailbox or oracle world.
The charge instruction and control transfers own the reduction counter. -/
theorem primitive_keeps_reductions (runtime : Runtime World) (actor : Nat)
    (process : Process World) (op : Prim) (operands : List FullVal) :
    KeepsReductions process.reds (op.eval runtime actor process operands) := by
  cases op
  all_goals
    simp only [Prim.eval, Runtime.callBif]
    simplifyPrimitive [evalIndependent, arithmetic, divRem, consume, mapGetMany]
  all_goals
    repeat' first
      | exact True.intro
      | exact map_put_keeps_reductions _ _ _ _
      | rfl
      | split

private theorem jump_quiet_progress {runtime : Runtime World} {before after : State World}
    {pc : Nat} {trace : Trace}
    (taken : FullMachine.jump runtime before pc = .next trace after)
    (quiet : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧
      (after.process.reds = before.process.reds → before.frame.point.pc < after.frame.point.pc) := by
  unfold FullMachine.jump at taken
  by_cases back : pc ≤ before.frame.point.pc
  · rw [ite_eq_left back] at taken
    unfold State.charge Spec.charge at taken
    by_cases exhausted : before.process.reds = 0
    · simp [exhausted, yieldTrace] at taken
      rw [← taken.1] at quiet
      cases quiet
    · simp [exhausted, State.atPc] at taken
      obtain ⟨_, rfl⟩ := taken
      change before.process.reds - 1 ≤ before.process.reds ∧
        (before.process.reds - 1 = before.process.reds → _)
      omega
  · simp only [ite_eq_right back, TracedStep.next.injEq] at taken
    obtain ⟨_, rfl⟩ := taken
    exact ⟨Nat.le_refl _, fun _ => Nat.lt_of_not_ge back⟩


private theorem quiet_suffix {a b : Trace} (quiet : schedulerObs (a ++ b) = none) :
    schedulerObs b = none := by
  cases suffix : b.any Sim.BeamToSsa.FullTrace.yielded with
  | false => simp [schedulerObs, suffix]
  | true => simp [schedulerObs, List.any_append, suffix] at quiet

private theorem jump_next (runtime : Runtime World) (state : State World) (pc : Nat) :
    ∃ trace updated, FullMachine.jump runtime state pc = .next trace updated := by
  unfold FullMachine.jump
  split <;> exact ⟨_, _, rfl⟩

private theorem reference_charge_progress {runtime : Runtime World} {before after : State World}
    {cost : Nat} {trace : Trace}
    (taken : execTerm runtime program before (.checkReductions cost) = .next trace after)
    (quiet : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧ before.frame.point.pc < after.frame.point.pc := by
  simp only [execTerm, State.charge, Spec.charge] at taken
  by_cases exhausted : before.process.reds < cost
  · simp only [ite_eq_left exhausted, TracedStep.next.injEq] at taken
    rw [← taken.1] at quiet
    cases quiet
  · simp only [ite_eq_right exhausted, TracedStep.next.injEq] at taken
    obtain ⟨_, rfl⟩ := taken
    exact ⟨Nat.sub_le _ _, Nat.lt_succ_self _⟩

private theorem reference_primitive_progress {runtime : Runtime World} {before after : State World}
    {block : PrimBlock} {trace : Trace} (valid : NoReferenceHandlers before)
    (taken : execPrim runtime before block = .next trace after)
    (quiet : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧
      (after.process.reds = before.process.reds → before.frame.point.pc < after.frame.point.pc) := by
  unfold execPrim at taken
  cases args : block.args.mapM (Operand.read before.frame.regs) with
  | none => rw [args] at taken; cases taken
  | some values =>
    simp only [args] at taken
    have kept := primitive_keeps_reductions runtime before.currentModule before.process block.op values
    cases evaluated : block.op.eval runtime before.currentModule before.process values with
    | malformed => rw [evaluated] at taken; cases taken
    | values results process events =>
      rw [evaluated] at taken kept
      change process.reds = before.process.reds at kept
      simp only at taken
      split at taken
      · obtain ⟨_, rfl⟩ := TracedStep.next.inj taken
        exact ⟨Nat.le_of_eq kept, fun _ => Nat.lt_succ_self _⟩
      · cases taken
    | failed exception process events =>
      rw [evaluated] at taken kept
      change process.reds = before.process.reds at kept
      let changed := { before with process }
      cases failure : block.failBlock with
      | none =>
        change (match block.failBlock with
          | some pc => FullMachine.jump runtime changed pc
          | none => changed.raise exception).prepend events = .next trace after at taken
        simp only [failure] at taken
        rw [(valid.withProcess process).raise exception] at taken
        cases taken
      | some pc =>
        obtain ⟨localTrace, next, jumpTaken⟩ := jump_next runtime changed pc
        change (match block.failBlock with
          | some pc => FullMachine.jump runtime changed pc
          | none => changed.raise exception).prepend events = .next trace after at taken
        simp only [failure] at taken
        rw [jumpTaken] at taken
        obtain ⟨rfl, rfl⟩ := TracedStep.next.inj taken
        have progress := jump_quiet_progress jumpTaken (quiet_suffix quiet)
        change next.process.reds ≤ process.reds ∧
          (next.process.reds = process.reds → before.frame.point.pc < next.frame.point.pc) at progress
        simpa only [kept] using progress

private theorem reference_edge_progress {runtime : Runtime World} {before after : State World}
    {edge : Edge} {trace : Trace} (taken : execEdge runtime before edge = .next trace after)
    (quiet : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧
      (after.process.reds = before.process.reds → before.frame.point.pc < after.frame.point.pc) := by
  unfold execEdge at taken
  split at taken
  · cases taken
  · rename_i values read
    let regs := values.foldl (fun regs (dst, value) => regs.write dst value) before.frame.regs
    exact jump_quiet_progress (before := before.withRegs regs) taken quiet

private theorem reference_block_progress {runtime : Runtime World} {program : Program}
    {before after : State World} {trace : Trace} {block : Block}
    (fits : ReferenceBlock block) (valid : NoReferenceHandlers before)
    (localAt : ssaLocalBlock block = true)
    (taken : exec runtime program before block = .next trace after)
    (quiet : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧
      (after.process.reds = before.process.reds → before.frame.point.pc < after.frame.point.pc) := by
  cases block with
  | prim body => exact reference_primitive_progress valid taken quiet
  | control term =>
    cases term
    case condBr =>
      simp only [exec, execTerm] at taken
      split at taken
      · exact reference_edge_progress taken quiet
      · cases taken
    case checkReductions =>
      obtain ⟨reds, pc⟩ := reference_charge_progress (program := program) taken quiet
      exact ⟨reds, fun _ => pc⟩
    all_goals first | exact False.elim fits | contradiction

local elab "linkHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLink
  Lean.mkConstWithLevelParams
    (Lean.mkPrivateNameCore moduleName ((`BeamcProofs.Opt.FullPassSound.Gvn).append helper.getId))

private abbrev unlistedModule := linkHelper% reference_program_unlisted_module

private theorem linked_reference_bound {core : ssa.SsaProgram}
    {externals : Exports} {program : Program}
    (run : CoreToFullSsa.program core externals = some program) :
    ∀ m, (program.blocks m).size ≤
      (core.functions.val.map (fun f => (program.blocks f.mod_atom.val).size)).sum := by
  intro m
  by_cases listed : m ∈ core.functions.val.map (·.mod_atom.val)
  · obtain ⟨f, member, same⟩ := List.mem_map.mp listed
    rw [← same]
    exact List.le_sum_of_mem (List.mem_map_of_mem member)
  · rw [unlistedModule run listed]
    exact Nat.zero_le _

/-- Everything the reference bridge can execute from a legal export has a
bounded number of silent local steps per reduction. -/
noncomputable def reference_preemption {core : ssa.SsaProgram}
    {externals : Exports} {program : Program}
    (run : CoreToFullSsa.program core externals = some program) (runtime : Runtime World) :
    PreemptionCertificate (reachableLocalStep runtime program) := by
  let remaining := fun (s : State World) =>
    (program.blocks s.currentModule).size - s.frame.point.pc
  let bound := (core.functions.val.map (fun f => (program.blocks f.mod_atom.val).size)).sum
  refine .ofBoundedRank remaining bound
    (fun state => (Nat.sub_le _ _).trans (linked_reference_bound run state.currentModule)) ?_
  intro before trace after taken quiet
  obtain ⟨reached, localStep⟩ := restrictStep_next.mp taken
  obtain ⟨fullStep, localAt, _, sameModule⟩ := scopedStep_next.mp localStep
  have valid := empty_reference_handlers run reached
  unfold FullSsa.step at fullStep
  cases read : (program.blocks before.currentModule)[before.frame.point.pc]? with
  | none => rw [read] at fullStep; cases fullStep
  | some block =>
    rw [read] at fullStep
    simp only [ssaLocalPoint, read, Option.any_some] at localAt
    obtain ⟨reds, progress⟩ :=
      reference_block_progress (reference_code_shape run read) valid localAt fullStep quiet
    refine ⟨reds, fun same => ?_⟩
    have inside := (Array.getElem?_eq_some_iff.mp read).1
    have forward := progress same
    simp only [remaining, ← sameModule]
    omega

end BeamcProofs.Opt.FullPassSound.Gvn
