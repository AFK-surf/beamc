import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 27
  exceptionExitAtom := 21
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 28
  invokeBif := fun world _ => (.returned .nil, world)
  send := fun world _ _ value => (.returned value, world)
  wait := fun world _ _ => (.blocked, world)

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩

def linkage : Frontend.Linkage := ⟨TailCall.atoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩
def external : Exports := fun _ _ _ => .undefined
def literals : Nat → List (Option FullVal) := fun _ => []

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage (planFromAtoms table) literals).get (by with_unfolding_all rfl)

def source (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram :=
  LiftSourceNames.canonicalModules (decoded table).2 (decoded table).1

/-- The FunT index table of the target: the lambda (`FuncId` 1) is the module's FunT entry 0 with
one free variable. The canonical source names (`LiftSourceNames`, `closureNames` the identity on
FunT indices) key the closure by the same index. Without a table the reference translation refuses
`MakeFun` (fail-closed, `FUNINDEX-TOP`). -/
def funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable := some fun _ id => if id = 1 then some (0, 1) else none

def target : LiftSsaExt.Program :=
  (LiftSsaExt.program compiledProgram external funIndex).get (by with_unfolding_all rfl)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules linkage (planFromAtoms table) literals = some (decoded table) := by
  with_unfolding_all rfl

theorem target_projected : LiftSsaExt.program compiledProgram external funIndex = some target := by
  with_unfolding_all rfl

def initial (entry : Nat) (capture : Int) : State Unit :=
  State.initial ⟨31, entry⟩ process [.int capture]

def answer (capture : Int) : FullVal := .tuple [.int capture, .int 7]

def callTrace (index : Nat) : Trace := [.evFunCall (.local 31 index 0) []]

def result (index : Nat) (capture : Int) : Trace × Option (Final ⊕ State Unit) :=
  (callTrace index ++ [.evReturn (answer capture)], some (.inl (.returned (answer capture))))

/-- The first continuing state after CALL_FUN has the captured value as the
lambda's sole parameter and a saved continuation for the caller. -/
def Entered (step : State Unit → TracedStep (State Unit)) (fuel entry lambda resume : Nat)
    (capture : Int) : Prop :=
  ∃ callee, TracedStep.run step fuel (initial entry capture) = (callTrace 0, some (.inr callee)) ∧
    callee.frame.point = ⟨31, lambda⟩ ∧ callee.frame.regs 0 = some (.int capture) ∧
    callee.stack.length = 1 ∧
    (callee.stack.head?.map fun saved => saved.frame.point) = some ⟨31, resume⟩

theorem source_entries (table : ssa.atoms.AtomTable) :
    (source table).tables.exports 31 32 1 = .function 2 ∧
    (decoded table).2 31 = [(0, 0)] ∧
    ((source table).tables.funs 31 0).map (fun entry => (entry.pc, entry.signature)) =
      some (9, ⟨0, 1⟩) := by
  refine ⟨?_, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  have hc : (source table).tables.exports 31 32 1 = (decoded table).1.tables.exports 31 32 1 := by
    with_unfolding_all rfl
  rw [hc]
  have sp : (LiftGuard.projectSource linkage beamModule (literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := LiftOptimizedEcho.Fixture.TailCall.plannedContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

theorem target_entries :
    target.tables.exports 31 32 1 = .function 0 ∧
    (target.tables.funs 31 0).map (fun entry => (entry.pc, entry.signature)) = some (7, ⟨0, 1⟩) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem raw_returns (table : ssa.atoms.AtomTable) (capture : Int) :
    TracedStep.run (LiftGuard.sourceStep runtime (decoded table).1) 7 (initial 2 capture) =
      result 0 capture := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_enters (table : ssa.atoms.AtomTable) (capture : Int) :
    Entered (LiftGuard.sourceStep runtime (source table)) 3 2 9 5 capture := by
  exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl⟩

theorem source_returns (table : ssa.atoms.AtomTable) (capture : Int) :
    TracedStep.run (LiftGuard.sourceStep runtime (source table)) 7 (initial 2 capture) =
      result 0 capture := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_enters (capture : Int) :
    Entered (LiftSsaExt.step runtime target) 4 0 7 4 capture := by
  exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl⟩

theorem target_returns (capture : Int) :
    TracedStep.run (LiftSsaExt.step runtime target) 10 (initial 0 capture) = result 0 capture := by
  conv_lhs => cbv
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
