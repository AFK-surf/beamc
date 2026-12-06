import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Spec FullMachine LiftSsaExt
open BeamcProofs.Opt.FullPassSound (ExternalTraceRefines executionTraces)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcCore.Opt BeamcProofs.Opt BeamcProofs.Opt.Extracted

private def lowerBooleanSwitch (operand : FullSsa.Operand) (first second : FullVal × FullSsa.Edge)
    (fallback : FullSsa.Edge) : Option FullSsa.Block :=
  match first, second, fallback.arguments with
  | (.bool true, yes), (.bool false, no), (_, .param 0) :: _
  | (.bool false, no), (.bool true, yes), (_, .param 0) :: _ =>
    some (.control (.condBr operand yes no))
  | _, _, _ => none

/-- Lower reference rows, unprotected fixed-class raises, and switches
with a constant selector in place. A dynamic exact test can use the
standard guard row when either edge falls through and neither
edge installs parameters. A complete Boolean switch uses an ordinary
conditional edge and can bind parameters on both exits. Its default
must be stuck, matching the standard branch on a non-Boolean value. -/
def lowerBlock (block : LiftSsaExt.Block) (pc : Nat) : Option FullSsa.Block :=
  match block with
  | .reference block => some block
  | .primitive (.reference op) args writes failure => some (.prim ⟨op, args, writes, failure⟩)
  | .primitive (.raise kind) [arg] _ none =>
    some (.control (.throwException kind arg (.constant .nil)))
  | .select kind (.constant value) cases fallback =>
    let edge := selectDestination kind value cases fallback
    some (.control (.condBr (.constant (.bool true)) edge edge))
  | .select .Exact operand [(key, yes)] no =>
    if yes.arguments = [] ∧ no.arguments = [] then
      if yes.target = pc + 1 then
        some (.prim ⟨.requireExact, [operand, .constant key], [], some no.target⟩)
      else if no.target = pc + 1 then
        some (.prim ⟨.requireComparison .neExact [], [operand, .constant key], [], some yes.target⟩)
      else none
    else none
  | .select .Exact operand [first, second] fallback => lowerBooleanSwitch operand first second fallback
  | _ => none

/-- Keep every program counter and all linkage tables. A placeholder at an
unsupported row keeps indices stable for the representation check. -/
def project : LiftSsaExt.Program → FullSsa.Program
  | .reference code => code
  | .extended tables blocks =>
    { tables with blocks := fun m => (blocks m).mapIdx fun pc b =>
        (lowerBlock b pc).getD (.control (.ret (.param 0))) }

/-- A structural coverage condition on the actual linked rows. -/
def Representable (program : LiftSsaExt.Program) : Prop :=
  ∀ point block, program.fetch point = some block → (lowerBlock block point.pc).isSome

theorem reference_representable (code : FullSsa.Program) :
    Representable (.reference code) := by
  intro point block fetched
  obtain ⟨row, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
  rfl

/-- A register-selected exact branch has a representable extended program
with separate match and default return rows. -/
theorem exact_branch_representable :
    ∃ (tables : FullSsa.Program) (blocks : Nat → Array LiftSsaExt.Block),
      (LiftSsaExt.Program.extended tables blocks).fetch ⟨0, 0⟩ =
        some (.select .Exact (.param 1) [(.int 0, ⟨2, []⟩)] ⟨1, []⟩) ∧
      Representable (.extended tables blocks) := by
  let rows := fun _ : Nat =>
    #[LiftSsaExt.Block.select .Exact (.param 1) [(.int 0, ⟨2, []⟩)] ⟨1, []⟩,
      .reference (.control (.ret (.constant (.int 9)))),
      .reference (.control (.ret (.constant (.int 7))))]
  refine ⟨{ blocks := fun _ => #[], exports := fun _ _ _ => .undefined }, rows, rfl, ?_⟩
  rintro ⟨module, pc⟩ row fetched
  change (rows module)[pc]? = some row at fetched
  rcases pc with _ | _ | _ | pc
  · obtain rfl := Option.some.inj fetched.symm
    rfl
  · obtain rfl := Option.some.inj fetched.symm
    rfl
  · obtain rfl := Option.some.inj fetched.symm
    rfl
  · have outside : (rows module).size ≤ pc + 1 + 1 + 1 := by
      change 3 ≤ pc + 1 + 1 + 1
      omega
    rw [Array.getElem?_eq_none outside] at fetched
    cases fetched

/-- The typed branch installs different values in the same live successor
slot. Non-Boolean inputs select a statically unbound default operand. -/
theorem boolean_branch_representable :
    ∃ (tables : FullSsa.Program) (blocks : Nat → Array LiftSsaExt.Block),
      let yes : FullSsa.Edge := ⟨2, [(1, .constant (.int 7))]⟩
      let no : FullSsa.Edge := ⟨1, [(1, .constant (.int 9))]⟩
      (LiftSsaExt.Program.extended tables blocks).fetch ⟨0, 0⟩ =
        some (.select .Exact (.param 1) [(.bool true, yes), (.bool false, no)] ⟨1, [(0, .param 0)]⟩) ∧
      Representable (.extended tables blocks) := by
  let rows := fun _ : Nat =>
    #[LiftSsaExt.Block.select .Exact (.param 1)
      [(.bool true, ⟨2, [(1, .constant (.int 7))]⟩), (.bool false, ⟨1, [(1, .constant (.int 9))]⟩)]
      ⟨1, [(0, .param 0)]⟩,
      .reference (.control (.ret (.param 2))), .reference (.control (.ret (.param 2)))]
  refine ⟨{ blocks := fun _ => #[], exports := fun _ _ _ => .undefined }, rows, rfl, ?_⟩
  rintro ⟨module, pc⟩ row fetched
  change (rows module)[pc]? = some row at fetched
  have inside := (Array.getElem?_eq_some_iff.mp fetched).1
  change pc < 3 at inside
  rcases pc with _ | _ | _ | pc
  · obtain rfl := Option.some.inj fetched.symm
    rfl
  · obtain rfl := Option.some.inj fetched.symm
    rfl
  · obtain rfl := Option.some.inj fetched.symm
    rfl
  · omega

private theorem return_caller {program : LiftSsaExt.Program}
    (coverage : Representable program) (caller : Continuation) :
    program.returnCaller caller = caller := by
  unfold LiftSsaExt.Program.returnCaller
  split
  · split
    · rename_i fetched
      have := coverage _ _ fetched
      simp [lowerBlock] at this
    · rfl
  · rfl

private theorem return_input {World} {program : LiftSsaExt.Program}
    (coverage : Representable program) (s : State World) :
    program.returnInput s = s := by
  unfold LiftSsaExt.Program.returnInput
  split
  · rfl
  · rename_i caller _ stackEq
    rw [return_caller coverage caller, ← stackEq]

private theorem finish_tail {World} {program : LiftSsaExt.Program}
    (coverage : Representable program) (s : State World) (result : TracedStep (State World)) :
    program.finishTailCall s result = result := by
  cases result <;> simp only [LiftSsaExt.Program.finishTailCall]
  case next events next =>
    split
    · simp [return_caller coverage]
    · rfl

private theorem exec_exact_fallthrough {World : Type} (runtime : Runtime World)
    (p : LiftSsaExt.Program) (code : FullSsa.Program) (s : State World)
    (operand : FullSsa.Operand) (key : FullVal) (yes no : FullSsa.Edge)
    (fallthrough : yes.target = s.frame.point.pc + 1)
    (successArgs : yes.arguments = []) (failureArgs : no.arguments = []) :
    LiftSsaExt.exec runtime p s (.select .Exact operand [(key, yes)] no) =
      FullSsa.exec runtime code s (.prim ⟨.requireExact, [operand, .constant key], [], some no.target⟩) := by
  have keyRead : (FullSsa.Operand.constant key).read s.frame.regs = some key := rfl
  have forward : ¬ s.frame.point.pc + 1 ≤ s.frame.point.pc := by omega
  cases read : operand.read s.frame.regs with
  | none => simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, read]
  | some value =>
    cases hit : value.exactEq key
    · simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execEdge, FullSsa.execPrim,
        LiftSsaExt.selectDestination, LiftSsaExt.selectMatches, read, keyRead, hit, Prim.eval,
        failureArgs, FullMachine.State.withRegs]
      cases h : FullMachine.jump runtime s no.target <;> rfl
    · simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execEdge, FullSsa.execPrim,
        LiftSsaExt.selectDestination, LiftSsaExt.selectMatches, read, keyRead, hit, Prim.eval,
        successArgs, FullSsa.bindResults, FullMachine.jump, fallthrough, FullMachine.State.advance,
        FullMachine.State.withRegs, forward]
      rfl

private theorem exec_exact_default_fallthrough {World : Type} (runtime : Runtime World)
    (p : LiftSsaExt.Program) (code : FullSsa.Program) (s : State World)
    (operand : FullSsa.Operand) (key : FullVal) (yes no : FullSsa.Edge)
    (fallthrough : no.target = s.frame.point.pc + 1)
    (successArgs : yes.arguments = []) (failureArgs : no.arguments = []) :
    LiftSsaExt.exec runtime p s (.select .Exact operand [(key, yes)] no) =
      FullSsa.exec runtime code s
        (.prim ⟨.requireComparison .neExact [], [operand, .constant key], [], some yes.target⟩) := by
  have keyRead : (FullSsa.Operand.constant key).read s.frame.regs = some key := rfl
  have forward : ¬ s.frame.point.pc + 1 ≤ s.frame.point.pc := by omega
  cases read : operand.read s.frame.regs with
  | none => simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, read]
  | some value =>
    cases hit : value.exactEq key
    · simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execEdge, FullSsa.execPrim,
        LiftSsaExt.selectDestination, LiftSsaExt.selectMatches, read, keyRead, hit, Prim.eval,
        Spec.Comparison.test, failureArgs, FullSsa.bindResults, FullMachine.jump, fallthrough,
        FullMachine.State.advance, FullMachine.State.withRegs, forward]
      rfl
    · simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execEdge, FullSsa.execPrim,
        LiftSsaExt.selectDestination, LiftSsaExt.selectMatches, read, keyRead, hit, Prim.eval,
        Spec.Comparison.test, successArgs, FullMachine.State.withRegs]
      cases FullMachine.jump runtime s yes.target <;> rfl

private theorem exec_boolean_switch {World : Type} (runtime : Runtime World)
    (p : LiftSsaExt.Program) (code : FullSsa.Program) (s : State World)
    (operand : FullSsa.Operand) (first second : FullVal × FullSsa.Edge) (fallback : FullSsa.Edge)
    (row : FullSsa.Block) (lowered : lowerBooleanSwitch operand first second fallback = some row) :
    LiftSsaExt.exec runtime p s (.select .Exact operand [first, second] fallback) =
      FullSsa.exec runtime code s row := by
  unfold lowerBooleanSwitch at lowered
  split at lowered
  · rename_i fallbackEq
    cases lowered
    cases read : operand.read s.frame.regs with
    | none => simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, read]
    | some value =>
      simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, read]
      cases value <;> simp [LiftSsaExt.selectDestination, LiftSsaExt.selectMatches,
        FullVal.exactEq, FullSsa.execEdge, fallbackEq, FullSsa.Operand.read]
      case bool value => cases value <;> simp [FullVal.exactEq]
  · rename_i fallbackEq
    cases lowered
    cases read : operand.read s.frame.regs with
    | none => simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, read]
    | some value =>
      simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, read]
      cases value <;> simp [LiftSsaExt.selectDestination, LiftSsaExt.selectMatches,
        FullVal.exactEq, FullSsa.execEdge, fallbackEq, FullSsa.Operand.read]
      case bool value => cases value <;> simp [FullVal.exactEq]
  · cases lowered

theorem step_project {World} {program : LiftSsaExt.Program} (coverage : Representable program)
    (runtime : Runtime World) (s : State World) :
    LiftSsaExt.step runtime program s = FullSsa.step runtime (project program) s := by
  cases program with
  | reference => rfl
  | extended tables blocks =>
    cases fetched : (blocks s.currentModule)[s.frame.point.pc]? with
    | none =>
      simp [LiftSsaExt.step, FullSsa.step, project, fetched]
    | some block =>
      have covered := coverage s.frame.point block fetched
      cases lowered : lowerBlock block s.frame.point.pc with
      | none => simp [lowered] at covered
      | some row =>
        simp only [LiftSsaExt.step, fetched, FullSsa.step, project, Array.getElem?_mapIdx,
          Option.map_some, lowered, Option.getD_some]
        cases block with
        | reference body =>
          have same := Option.some.inj lowered
          subst row
          cases body with
          | prim => rfl
          | control term =>
            cases term with
            | callImport m f args mode | callApply m f args mode =>
              cases mode <;> simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm,
                LiftSsaExt.Program.tables, finish_tail coverage]
            | callClosure fn args mode =>
              cases mode <;> simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm,
                LiftSsaExt.Program.tables, finish_tail coverage]
            | ret | retMany => simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm,
                return_input coverage]
            | _ => rfl
        | primitive op args writes failure =>
          cases op <;> try (solve | cases lowered)
          case reference =>
            cases lowered
            apply LiftSsaExt.exec_reference_primitive
          case raise =>
            cases args with
            | nil => cases lowered
            | cons arg tail =>
              cases tail with
              | cons => cases lowered
              | nil =>
                cases failure <;> cases lowered
                apply LiftSsaExt.exec_raise_primitive
        | select kind operand cases fallback =>
          cases operand with
          | constant =>
            cases lowered
            rfl
          | param slot =>
            cases kind with
            | TupleArity => cases lowered
            | Exact =>
              cases cases with
              | nil => cases lowered
              | cons first rest =>
                cases rest with
                | cons second more =>
                  cases more with
                  | nil => exact exec_boolean_switch runtime _ _ s _ first second fallback row lowered
                  | cons => cases lowered
                | nil =>
                  obtain ⟨key, yes⟩ := first
                  simp only [lowerBlock] at lowered
                  split at lowered
                  · rename_i arguments
                    split at lowered
                    · rename_i next
                      cases lowered
                      exact exec_exact_fallthrough runtime _ _ s _ key yes fallback
                        next arguments.1 arguments.2
                    · split at lowered
                      · rename_i next
                        cases lowered
                        exact exec_exact_default_fallthrough runtime _ _ s _ key yes fallback
                          next arguments.1 arguments.2
                      · cases lowered
                  · cases lowered
        | _ => cases lowered

theorem continuing_steps {World} {program : LiftSsaExt.Program} {runtime : Runtime World}
    {s t : State World} {events : Trace} (coverage : Representable program)
    (steps : Steps (LiftSsaExt.step runtime program) s events t) :
    Steps (FullSsa.step runtime (project program)) s events t := by
  rwa [← funext (step_project coverage runtime)]

def executionTraces {World} (runtime : Runtime World) (program : LiftSsaExt.Program)
    (s : State World) (events : Trace) : Prop :=
  ∃ fuel, (TracedStep.run (LiftSsaExt.step runtime program) fuel s).1 = events

/-- The bridge preserves every finite prefix, including terminal, suspended or
stuck execution. It uses the exact target state and event payloads. -/
theorem traces_project {World} {program : LiftSsaExt.Program} (coverage : Representable program)
    (runtime : Runtime World) (s : State World) :
    executionTraces runtime program s =
      FullPassSound.executionTraces runtime (project program) s := by
  unfold executionTraces FullPassSound.executionTraces
  rw [funext (step_project coverage runtime)]

/-- A backend certificate ending at the standard SSA trace interface may be
composed with the linked production trace on representable code. -/
theorem backend_refines {World} {program : LiftSsaExt.Program} {runtime : Runtime World}
    {s : State World} {backend : Trace → Prop} (coverage : Representable program)
    (refines : ExternalTraceRefines backend
      (FullPassSound.executionTraces runtime (project program) s)) :
    ExternalTraceRefines backend (executionTraces runtime program s) := by
  rwa [traces_project coverage]

theorem linked_reference_project {core : ssa.SsaProgram} {external : Exports}
    {full : FullSsa.Program} (linked : CoreToFullSsa.program core external = some full) :
    ∃ lifted, LiftSsaExt.program core external = some lifted ∧
      Representable lifted ∧ project lifted = full :=
  ⟨.reference full, LiftSsaExt.program_reference linked, reference_representable full, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical
