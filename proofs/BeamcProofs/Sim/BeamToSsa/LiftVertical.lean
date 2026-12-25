import Batteries.Tactic.OpenPrivate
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

/-- Lower reference rows, unprotected fixed-class raises, and supported
switches in place. A dynamic exact test can use the standard guard row
when either edge falls through and neither edge installs parameters.
A production conditional branch retains both of its parameterized edges. -/
def lowerBlock (block : LiftSsaExt.Block) (pc : Nat) : Option FullSsa.Block :=
  match block with
  | .reference block => some block
  | .primitive op args writes failure =>
    some (CoreToFullSsa.lowerPrimitive (CoreToFullSsa.toExt op) args writes failure)
  | .select kind operand cases fallback =>
    some (CoreToFullSsa.lowerSelect (CoreToFullSsa.selectKind kind) operand cases fallback pc)
  | _ => none

/-- The edge a wait resumes along: the closing `Jump` of its block, which the lifter puts in the
next row (`CoreToFullSsa.term` lowers `Jump` to an unconditional `condBr`). -/
def resumeOf : Option LiftSsaExt.Block → Option FullSsa.Edge
  | some (.reference (.control (.condBr (.constant (.bool true)) edge _))) => some edge
  | _ => none

/-- A row `lowerBlock` does not lower: the `FullSsa.ExtBlock` row `CoreToFullSsa.programExt` gives
the same instruction (`LIFT-PROJECT`). A wait takes its resume edge from the next row (`resumeOf`);
a wait without one, which `programExt` never accepts, keeps the placeholder. `rowOf` never reads the
last case: `lowerBlock` lowers those rows. -/
def extRow (block : LiftSsaExt.Block) (next : Option LiftSsaExt.Block) : FullSsa.Block :=
  match block with
  | .landing kind writes => .ext (.landing kind writes)
  | .caughtPrimitive op args writes handler =>
    .ext (.caughtPrimitive (CoreToFullSsa.toExt op) args writes handler)
  | .caughtCall call handler => .ext (.caughtCall call handler)
  | .recvPeek message flag => .ext (.recvPeek message flag)
  | .recvWait duration timedOut =>
    match resumeOf next with
    | some resume => .ext (.recvWait duration timedOut resume)
    | none => .control (.ret (.param 0))
  | .recvWaitForever =>
    match resumeOf next with
    | some resume => .ext (.recvWaitForever resume)
    | none => .control (.ret (.param 0))
  | .reference _ | .primitive .. | .select .. => .control (.ret (.param 0))

/-- The `FullSsa` row of `block` at `pc`, followed by the row `next`: `lowerBlock`'s standard row
where there is one, else the extended row (`extRow`). -/
def rowOf (block : LiftSsaExt.Block) (pc : Nat) (next : Option LiftSsaExt.Block) : FullSsa.Block :=
  (lowerBlock block pc).getD (extRow block next)

/-- The `FullSsa` row of the row `block` at `pc` of `rows`. -/
def projectRow (rows : Array LiftSsaExt.Block) (pc : Nat) (block : LiftSsaExt.Block) : FullSsa.Block :=
  rowOf block pc rows[pc + 1]?

/-- Keep every program counter and all linkage tables: a row `lowerBlock` lowers becomes that
standard row, any other row its extended row (`projectRow`). -/
def project : LiftSsaExt.Program → FullSsa.Program
  | .reference code => code
  | .extended tables blocks =>
    { tables with blocks := fun m => (blocks m).mapIdx (projectRow (blocks m)) }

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

open private execPrimitive from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-- The lift primitive and its `FullSsa` extended form (`CoreToFullSsa.toExt`) evaluate alike. -/
theorem eval_toExt {World : Type} (runtime : Runtime World) (caller : Nat) (process : Process World) :
    ∀ (op : LiftSsaExt.Primitive) (values : List FullVal),
      (CoreToFullSsa.toExt op).eval runtime caller process values = op.eval runtime caller process values := by
  intro op
  induction op with
  | boxBool inner ih =>
    intro values
    simp only [CoreToFullSsa.toExt, FullSsa.ExtPrim.eval, Primitive.eval, ih]
    split <;> simp_all
  | comparison names k =>
    intro values
    rcases values with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      cases k <;> simp [CoreToFullSsa.toExt, FullSsa.ExtPrim.eval, Primitive.eval, CoreToFullSsa.extCmp,
        LiftCompare.comparisonResult, FullSsa.ExtCmp.result]
    all_goals (split <;> simp_all)
  | _ =>
    intro values
    rcases values with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp [CoreToFullSsa.toExt, FullSsa.ExtPrim.eval, Primitive.eval]
    all_goals first
      | (split <;> simp_all)
      | (cases a <;> (try cases b) <;>
          simp_all [CoreToFullSsa.toExt, FullSsa.ExtPrim.eval, Primitive.eval])

/-- **An uncaught lift primitive executes as its `CoreToFullSsa.lowerPrimitive` row.** -/
theorem exec_lowerPrimitive {World : Type} (runtime : Runtime World) (p : LiftSsaExt.Program)
    (code : FullSsa.Program) (s : State World) (op : LiftSsaExt.Primitive)
    (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
    LiftSsaExt.exec runtime p s (.primitive op args writes failure) =
      FullSsa.exec runtime code s (CoreToFullSsa.lowerPrimitive (CoreToFullSsa.toExt op) args writes failure) := by
  have generic : ∀ (e : FullSsa.ExtPrim), e = CoreToFullSsa.toExt op →
      LiftSsaExt.exec runtime p s (.primitive op args writes failure) =
        FullSsa.exec runtime code s (.ext (.primitive e args writes failure)) := by
    rintro e rfl
    simp only [LiftSsaExt.exec, execPrimitive, FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive,
      eval_toExt]
    rfl
  cases op with
  | reference old => exact LiftSsaExt.exec_reference_primitive runtime p code s old args writes failure
  | bsTestTail width => exact LiftSsaExt.exec_test_tail_primitive runtime p code s width args writes failure
  | raise kind =>
    rcases args with _ | ⟨arg, _ | ⟨b, rest⟩⟩
    · exact generic _ rfl
    · cases failure with
      | none => exact LiftSsaExt.exec_raise_primitive runtime p code s kind arg writes
      | some _ => exact generic _ rfl
    · exact generic _ rfl
  | _ => exact generic _ rfl

/-- **A lift select executes as its `CoreToFullSsa.lowerSelect` row.** -/
theorem exec_lowerSelect {World : Type} (runtime : Runtime World) (p : LiftSsaExt.Program)
    (code : FullSsa.Program) (s : State World) (kind : ssa.SwitchKind) (operand : FullSsa.Operand)
    (cases : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge) :
    LiftSsaExt.exec runtime p s (.select kind operand cases fallback) =
      FullSsa.exec runtime code s
        (CoreToFullSsa.lowerSelect (CoreToFullSsa.selectKind kind) operand cases fallback s.frame.point.pc) := by
  have generic : LiftSsaExt.exec runtime p s (.select kind operand cases fallback) =
      FullSsa.exec runtime code s (.ext (.select (CoreToFullSsa.selectKind kind) operand cases fallback)) := by
    simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execExt, CoreToFullSsa.liftSelectDestination_eq]
    rfl
  cases operand with
  | constant v =>
    simp only [CoreToFullSsa.lowerSelect]
    rw [← CoreToFullSsa.liftSelectDestination_eq]
    rfl
  | param slot =>
    cases kind with
    | TupleArity => exact generic
    | Exact =>
      rcases cases with _ | ⟨⟨key, yes⟩, _ | ⟨c2, rest⟩⟩
      · exact generic
      · simp only [CoreToFullSsa.selectKind, CoreToFullSsa.lowerSelect]
        split
        · rename_i arguments
          split
          · rename_i next
            exact exec_exact_fallthrough runtime _ _ s _ key yes fallback next arguments.1 arguments.2
          · split
            · rename_i next
              exact exec_exact_default_fallthrough runtime _ _ s _ key yes fallback next arguments.1 arguments.2
            · exact generic
        · exact generic
      · exact generic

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
        simp only [LiftSsaExt.step, fetched, FullSsa.step, project, projectRow, rowOf, Array.getElem?_mapIdx,
          Option.map_some, lowered, Option.getD_some]
        cases block with
        | reference body =>
          have same := Option.some.inj lowered
          subst row
          cases body with
          | ext body =>
            cases body with
            | nifStart modOp funOp arityOp args writes boxed =>
              refine (finish_tail coverage _ _ _).trans ?_
              simp only [FullSsa.exec, FullSsa.execExt]
            | _ => first | rfl | exact FullSsa.execExt_congr runtime s _ rfl rfl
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
          exact exec_lowerPrimitive runtime _ _ s op args writes failure
        | select kind operand cases fallback =>
          cases lowered
          exact exec_lowerSelect runtime _ _ s kind operand cases fallback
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
