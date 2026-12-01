import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound.Counterexamples

open Spec FullMachine FullSsa
open Sim.BeamToSsa.FullTrace (reductionMachine)
open Mach (QuietRun)

private def constant7 (slot : Nat) : Block :=
  .prim ⟨.move, [.constant (.int 7)], [slot], none⟩

private def functionBody (body : Array Block) (arity : Nat) : Program where
  blocks := fun modAtom => if modAtom = 0 then body else #[]
  exports := fun modAtom funAtom args =>
    if modAtom = 0 ∧ funAtom = 1 ∧ args = arity then .function 0 else .undefined

private def gvnSource : Program :=
  functionBody #[constant7 0, constant7 1, .control (.ret (.param 2))] 0

private def gvnTarget : Program :=
  functionBody #[constant7 0, .control (.ret (.param 1))] 0

private def interior (process : Process World) : State World :=
  State.initial ⟨0, 1⟩ process [.int 99]

/-- The dominating definition establishes the equation at reachable states.
The legacy interface also includes states whose registers violate that equation. -/
theorem gvn_not_refines_from_arbitrary_pc (runtime : Runtime World) (process : Process World) :
    ¬ ObservableTraceRefines (executionTraces runtime gvnTarget (interior process))
      (executionTraces runtime gvnSource (interior process)) := by
  intro refines
  obtain ⟨trace, ⟨fuel, rfl⟩, projected⟩ :=
    refines [.evReturn (.int 99)] ⟨_, ⟨1, rfl⟩, rfl⟩
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      change [Event.evReturn (.int 7)] = [Event.evReturn (.int 99)] at projected
      injection projected with returned
      injection returned with value
      injection value with integer
      omega

private def dualSource : Program :=
  functionBody #[.control (.ret (.param 1))] 1

private def dualTarget : Program :=
  functionBody #[
    .prim ⟨.unboxI64, [.param 1], [1], some 2⟩,
    .control (.callWorker 3 [.i64] [.param 2] .tail),
    .control (.ret (.param 1)),
    .prim ⟨.boxI64, [.param 1], [1], none⟩,
    .control (.ret (.param 2))] 1

private theorem quietStep_exists {M : Mach.RedsMachine} {n : Nat} {a b : M.St}
    (run : QuietRun M (n + 1) a b) : ∃ mid, M.step a none mid := by
  cases run with
  | succ step _ => exact ⟨_, step⟩

/-- At the boxed export entry the source returns immediately, while the
target has a quiet transition before its worker call. -/
theorem dual_abi_not_quiet_refines (runtime : Runtime World) (process : Process World) :
    ¬ QuietRunRefines (step runtime dualTarget) (step runtime dualSource) := by
  let before := State.initial ⟨0, 0⟩ process [.int 7]
  let after := before.advance.withRegs (before.frame.regs.write 1 (.i64 7))
  let point : State World → Nat := fun s => s.frame.point.pc
  let edge : Nat → Nat → Prop := fun _ _ => True
  let check : Nat → Prop := fun _ => False
  have targetStep : step runtime dualTarget before = .next [] after := rfl
  have sourceStep : step runtime dualSource before =
      .done [.evReturn (.int 7)] (.returned (.int 7)) := rfl
  have targetQuiet : QuietRun (reductionMachine (step runtime dualTarget) point edge check)
      1 before after :=
    .succ ⟨[], targetStep, rfl⟩
      (QuietRun.zero (M := reductionMachine (step runtime dualTarget) point edge check) after)
  intro quiet
  obtain ⟨steps, positive, run⟩ := quiet point edge check targetQuiet
  cases steps with
  | zero => omega
  | succ steps =>
    obtain ⟨_, trace, sourceNext, _⟩ := quietStep_exists run
    rw [sourceStep] at sourceNext
    contradiction

private def closureSource : Program :=
  functionBody #[
    .control (.callClosure (.param 1) [] .tail),
    constant7 0, constant7 1, .control (.ret (.param 2))] 1

private def closureTarget : Program :=
  functionBody #[
    .control (.callClosure (.param 1) [] .tail),
    constant7 0, .control (.ret (.param 1))] 1

private def forgedEntry : ExportedCall :=
  ⟨0, 1, [.fn (.local 0 2 0) [.int 99]]⟩

private def closureStart (process : Process World) : State World :=
  State.initial ⟨0, 0⟩ { process with reds := 1 } forgedEntry.args

/-- An interior code pointer still enters via a callable export: being boxed
does not make a closure a valid value for the linked program. -/
theorem gvn_export_with_interior_closure (runtime : Runtime World) (process : Process World) :
    forgedEntry.entry closureSource = some ⟨0, 0⟩ ∧
    forgedEntry.entry closureTarget = some ⟨0, 0⟩ ∧
    ¬ ObservableTraceRefines (executionTraces runtime closureTarget (closureStart process))
      (executionTraces runtime closureSource (closureStart process)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro refines
  obtain ⟨trace, ⟨fuel, rfl⟩, observed⟩ := refines
    [.evFunCall (.local 0 2 0) [], .evReturn (.int 99)] ⟨_, ⟨2, rfl⟩, rfl⟩
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    cases fuel with
    | zero =>
      have lengths := congrArg List.length observed
      change 1 = 2 at lengths
      omega
    | succ fuel =>
      cases fuel with
      | zero =>
        have lengths := congrArg List.length observed
        change 1 = 2 at lengths
        omega
      | succ fuel =>
        change [Event.evFunCall (.local 0 2 0) [], Event.evReturn (.int 7)] =
          [Event.evFunCall (.local 0 2 0) [], Event.evReturn (.int 99)] at observed
        have last := congrArg List.tail observed
        change [Event.evReturn (.int 7)] = [Event.evReturn (.int 99)] at last
        injection last with returned
        injection returned with value
        injection value with integer
        omega

end BeamcProofs.Opt.FullPassSound.Counterexamples
