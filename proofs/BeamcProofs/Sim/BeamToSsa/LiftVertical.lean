import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtLift

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

set_option Elab.async false
set_option maxHeartbeats 2000000

open Spec FullMachine LiftSsaExt
open BeamcProofs.Opt.FullPassSound (ExternalTraceRefines executionTraces)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open Aeneas.Std beamc_core BeamcCore.Opt BeamcProofs.Opt BeamcProofs.Opt.Extracted

/-- Lower a lift row in place to the `FullSsa` row `programExt` emits for it: a reference row
as is, an uncaught primitive by `CoreToFullSsa.lowerPrimitive` (its reference form, a fixed-class
raise, or an extended primitive row) and a select by `CoreToFullSsa.lowerSelect` (an unconditional
edge on a constant, a guard row for a single-key exact test with a fall-through edge, or an extended
select row). Both sides call the same row functions. Landings, caught rows and receive rows are not
lowered yet. -/
def lowerBlock (block : LiftSsaExt.Block) (pc : Nat) : Option FullSsa.Block :=
  match block with
  | .reference block => some block
  | .primitive op args writes failure =>
    some (CoreToFullSsa.lowerPrimitive (CoreToFullSsa.toExt op) args writes failure)
  | .select kind value cases fallback =>
    some (CoreToFullSsa.lowerSelect (CoreToFullSsa.selectKind kind) value cases fallback pc)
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
    (coverage : Representable program) (s : State World) (returns : Bool)
    (result : TracedStep (State World)) :
    program.finishTailCall s returns result = result := by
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

/-- An uncaught lift primitive runs as the row `CoreToFullSsa.lowerPrimitive` gives it. -/
theorem exec_lower_primitive {World : Type} (runtime : Runtime World) (p : LiftSsaExt.Program)
    (code : FullSsa.Program) (s : State World) (op : LiftSsaExt.Primitive) (args : List FullSsa.Operand)
    (writes : List Nat) (failure : Option Nat) :
    LiftSsaExt.exec runtime p s (.primitive op args writes failure) =
      FullSsa.exec runtime code s (CoreToFullSsa.lowerPrimitive (CoreToFullSsa.toExt op) args writes failure) := by
  have generic := LiftSsaExt.exec_ext_primitive runtime p code s op (CoreToFullSsa.toExt op) args writes failure
    (fun caller process values => CoreToFullSsa.eval_toExt runtime caller process op values)
  cases op with
  | reference op => exact LiftSsaExt.exec_reference_primitive runtime p code s op args writes failure
  | bsTestTail width => exact LiftSsaExt.exec_test_tail_primitive runtime p code s width args writes failure
  | raise kind =>
    rcases args with _ | ⟨arg, _ | ⟨b, rest⟩⟩
    · exact generic
    · cases failure with
      | none => exact LiftSsaExt.exec_raise_primitive runtime p code s kind arg writes
      | some _ => exact generic
    · exact generic
  | _ => exact generic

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
          | ext _ => first | rfl | exact FullSsa.execExt_congr runtime s _ rfl rfl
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
          cases lowered
          exact exec_lower_primitive runtime _ _ s op args writes failure
        | select kind operand cases fallback =>
          cases lowered
          cases operand with
          | constant => cases kind <;> rfl
          | param slot =>
            cases kind with
            | TupleArity => rfl
            | Exact =>
              cases cases with
              | nil => rfl
              | cons first rest =>
                cases rest with
                | cons => rfl
                | nil =>
                  obtain ⟨key, yes⟩ := first
                  simp only [CoreToFullSsa.lowerSelect, CoreToFullSsa.selectKind]
                  split
                  · rename_i arguments
                    split
                    · rename_i next
                      exact exec_exact_fallthrough runtime _ _ s _ key yes fallback
                        next arguments.1 arguments.2
                    · split
                      · rename_i next
                        exact exec_exact_default_fallthrough runtime _ _ s _ key yes fallback
                          next arguments.1 arguments.2
                      · rfl
                  · rfl
        | _ => cases lowered

/-- Reference lowering of an extracted SSA branch preserves the two actual
edge bindings, including nonempty argument lists on either arm. -/
theorem branch_term_block {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {cond : ssa.ValId} {yes no : ssa.BlockId}
    {yesArgs noArgs : alloc.vec.Vec ssa.ValId} {yesEdge noEdge : FullSsa.Edge}
    (yesLowered : CoreToFullSsa.edge f base entry yes yesArgs.val = some yesEdge)
    (noLowered : CoreToFullSsa.edge f base entry no noArgs.val = some noEdge) :
    LiftSsaExt.termBlock f base entry (.Branch cond yes yesArgs no noArgs) link =
      some (.reference (.control (.condBr (CoreToFullSsa.operand entry cond) yesEdge noEdge))) := by
  apply LiftSsaExt.termBlock_reference
  simp [LiftSsaExt.term, CoreToFullSsa.term, yesLowered, noLowered]

/-- A linked conditional executes its chosen edge with the same register
writes and reduction charge in both machines. -/
theorem branch_step_project {World : Type} {program : LiftSsaExt.Program}
    (coverage : Representable program) (runtime : Runtime World) (s : State World)
    {condition : FullSsa.Operand} {yes no : FullSsa.Edge} {takeYes : Bool}
    (fetched : program.fetch s.frame.point = some (.reference (.control (.condBr condition yes no))))
    (read : condition.read s.frame.regs = some (.bool takeYes)) :
    FullSsa.step runtime (project program) s =
      FullSsa.execEdge runtime s (if takeYes then yes else no) := by
  rw [← step_project coverage runtime, LiftSsaExt.step_of_fetch runtime program s fetched]
  simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, read]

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
    {full : FullSsa.Program} (linked : CoreToFullSsa.program core external funIndex = some full) :
    ∃ lifted, LiftSsaExt.program core external funIndex = some lifted ∧
      Representable lifted ∧ project lifted = full :=
  ⟨.reference full, LiftSsaExt.program_reference linked, reference_representable full, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical
