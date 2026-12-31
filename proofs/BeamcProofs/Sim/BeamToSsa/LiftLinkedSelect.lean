import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

/-- Whole-program linking exposes the actual symbolic SELECT_VAL or
SELECT_TUPLE_ARITY row with its ordered cases and parameterized default. -/
theorem linked_select_row {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction} {base row : Nat}
    {entry source : ssa.SsaBlock} {selector : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : ssa.BlockId}
    {fallbackArgs : alloc.vec.Vec ssa.ValId}
    {arms : List (FullVal × FullSsa.Edge)} {otherwise : FullSsa.Edge}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[row]? = some source)
    (control : source.term = .Switch selector kind cases fallback fallbackArgs)
    (loweredArms : cases.val.mapM (fun c =>
      (CoreToFullSsa.edge f base entry.params.val c.target c.args.val).map (switchKey c.key, ·)) = some arms)
    (loweredDefault : CoreToFullSsa.edge f base entry.params.val fallback fallbackArgs.val = some otherwise) :
    (Program.extended tables rows).fetch ⟨f.mod_atom.val,
      CoreToFullSsa.blockPc f base row + source.instrs.val.length⟩ =
      some (.select kind (CoreToFullSsa.operand entry.params.val selector) arms otherwise) := by
  obtain ⟨actualEntry, body, head, lowered, fetched, _⟩ := linked_rows_at linked member placed _ _ sourceAt
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  simp only [control, termBlock, loweredArms, loweredDefault] at lowered
  cases lowered
  exact fetched

/-- If no preceding key matches, dispatch takes this first match,
regardless of any subsequent cases. -/
theorem select_first_match {α : Type} (kind : ssa.SwitchKind) (value key : FullVal)
    (before after : List (FullVal × α)) (target fallback : α)
    (earlierMiss : ∀ pair ∈ before, selectMatches kind value pair.1 = false)
    (hit : selectMatches kind value key = true) :
    selectDestination kind value (before ++ (key, target) :: after) fallback = target := by
  have absent : before.find? (fun pair => selectMatches kind value pair.1) = none :=
    List.find?_eq_none.mpr fun pair member => by simp [earlierMiss pair member]
  simp [selectDestination, List.find?_append, absent, hit]

/-- Only exhausting all cases takes the linked default edge. -/
theorem select_default {α : Type} (kind : ssa.SwitchKind) (value : FullVal)
    (cases : List (FullVal × α)) (fallback : α)
    (miss : ∀ pair ∈ cases, selectMatches kind value pair.1 = false) :
    selectDestination kind value cases fallback = fallback := by
  have absent : cases.find? (fun pair => selectMatches kind value pair.1) = none :=
    List.find?_eq_none.mpr fun pair member => by simp [miss pair member]
  simp [selectDestination, absent]

/-- A non-tuple cannot match a tuple-arity arm, even if its value equals
one of the numeric arity keys. -/
theorem tuple_arity_non_tuple_default {α : Type} (value : FullVal)
    (cases : List (FullVal × α)) (fallback : α) (nonTuple : ∀ fields, value ≠ .tuple fields) :
    selectDestination .TupleArity value cases fallback = fallback := by
  apply select_default
  intro pair _
  cases value <;> first | rfl | (exfalso; exact nonTuple _ rfl)

/-- The actual linked row applies the selected edge with its ordinary
parameter writes and reduction charge. -/
theorem select_step_of_fetch (runtime : Runtime World) (program : Program) (state : State World)
    {kind : ssa.SwitchKind} {selector : FullSsa.Operand} {arms : List (FullVal × FullSsa.Edge)}
    {fallback : FullSsa.Edge} {value : FullVal}
    (fetched : program.fetch state.frame.point = some (.select kind selector arms fallback))
    (read : selector.read state.frame.regs = some value) :
    step runtime program state = FullSsa.execEdge runtime state (selectDestination kind value arms fallback) := by
  rw [step_of_fetch runtime program state fetched]
  simp only [exec, read]

/-- A matching or default arm reads all edge arguments before installing
the destination registers. The actual jump determines whether to charge. -/
theorem select_edge_bindings (runtime : Runtime World) (program : Program) (state : State World)
    {kind : ssa.SwitchKind} {selector : FullSsa.Operand} {arms : List (FullVal × FullSsa.Edge)}
    {fallback edge : FullSsa.Edge} {value : FullVal} {bindings : List (Nat × FullVal)}
    (fetched : program.fetch state.frame.point = some (.select kind selector arms fallback))
    (read : selector.read state.frame.regs = some value)
    (chosen : selectDestination kind value arms fallback = edge)
    (readArgs : edge.arguments.mapM (fun (slot, operand) =>
      (operand.read state.frame.regs).map (slot, ·)) = some bindings) :
    step runtime program state =
      jump runtime (state.withRegs (bindings.foldl (fun regs (slot, val) => regs.write slot val)
        state.frame.regs)) edge.target := by
  rw [select_step_of_fetch runtime program state fetched read, chosen]
  simp only [FullSsa.execEdge, readArgs]

/-- Prepend a selected edge to a terminating branch execution, keeping any
scheduler event from the branch in front of the branch's own trace. -/
theorem select_terminal_run (runtime : Runtime World) (program : Program)
    {state next : State World} {kind : ssa.SwitchKind} {selector : FullSsa.Operand}
    {arms : List (FullVal × FullSsa.Edge)} {fallback : FullSsa.Edge} {value : FullVal}
    {branchEvents events : Trace} {fuel : Nat} {final : Final}
    (fetched : program.fetch state.frame.point = some (.select kind selector arms fallback))
    (read : selector.read state.frame.regs = some value)
    (taken : FullSsa.execEdge runtime state (selectDestination kind value arms fallback) = .next branchEvents next)
    (ran : TracedStep.run (step runtime program) fuel next = (events, some (.inl final))) :
    TracedStep.run (step runtime program) (fuel + 1) state =
      (branchEvents ++ events, some (.inl final)) := by
  simp only [TracedStep.run, select_step_of_fetch runtime program state fetched read, taken, ran]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
