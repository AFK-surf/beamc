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

private def interiorDirectCall : Block :=
  .control (.callDirect 2 [.constant (.int 99)] .tail)

private def interiorDirectSource : Program :=
  functionBody #[interiorDirectCall, constant7 0, constant7 1, .control (.ret (.param 2))] 0

private def interiorDirectTarget : Program :=
  functionBody #[interiorDirectCall, constant7 0, .control (.ret (.param 1))] 0

/-- A raw FullSSA direct call can bypass the definition at the callee's
entry even when the external entry and all its argument values are valid.
A GVN checker must ensure internal direct calls enter declared functions. -/
theorem gvn_requires_direct_call_entry (runtime : Runtime World) (process : Process World) :
    let call : ExportedCall := ⟨0, 1, []⟩
    let initial := State.initial ⟨0, 0⟩ { process with reds := 2 } call.args
    call.ValidFor interiorDirectSource ∧
    call.entry interiorDirectSource = some ⟨0, 0⟩ ∧
    call.entry interiorDirectTarget = some ⟨0, 0⟩ ∧
    ¬ ObservableTraceRefines (executionTraces runtime interiorDirectTarget initial)
      (executionTraces runtime interiorDirectSource initial) := by
  dsimp only
  refine ⟨by simp [ExportedCall.ValidFor], rfl, rfl, ?_⟩
  intro refines
  obtain ⟨trace, ⟨fuel, rfl⟩, projected⟩ :=
    refines [.evReturn (.int 99)] ⟨_, ⟨2, rfl⟩, rfl⟩
  cases fuel with
  | zero => contradiction
  | succ fuel =>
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

private def closureCaller : Program :=
  functionBody #[
    .control (.callClosure (.param 1) [] .tail),
    constant7 0, .control (.ret (.param 1))] 1

private def interiorClosure : ExportedCall :=
  ⟨0, 1, [.fn (.local 0 2 0) [.int 99]]⟩

/-- A boxed value cannot enter the certified call relation if its lambda
identity is absent from the linked table. -/
theorem exported_call_rejects_unknown_local_fun :
    interiorClosure.entry closureCaller = some ⟨0, 0⟩ ∧
      ¬ interiorClosure.ValidFor closureCaller := by
  refine ⟨rfl, ?_⟩
  intro valid
  have closure := valid (.fn (.local 0 2 0) [.int 99]) (by simp [interiorClosure])
  cases closure with
  | localFun found _ => contradiction

private def linkedClosure (pc : Nat) : Program :=
  { (functionBody #[
      .control (.callClosure (.param 1) [] .tail),
      .control (.ret (.constant (.int 7))),
      .control (.ret (.constant (.int 7)))] 1) with
    funs := fun modAtom index => if modAtom = 0 ∧ index = 9 then some ⟨pc, ⟨0, 0⟩⟩ else none }

private def linkedCall : ExportedCall := ⟨0, 1, [.fn (.local 0 9 0) []]⟩

/-- Moving the lambda from PC 1 to PC 2 preserves both entry provenance and
the exact observable call identity. -/
theorem relocated_lambda_trace (runtime : Runtime World) (process : Process World) :
    linkedCall.ValidFor (linkedClosure 1) ∧ linkedCall.ValidFor (linkedClosure 2) ∧
    let initial := State.initial ⟨0, 0⟩ { process with reds := 1 } linkedCall.args
    let trace := [.evFunCall (.local 0 9 0) [], .evReturn (.int 7)]
    (TracedStep.run (step runtime (linkedClosure 1)) 2 initial).1 = trace ∧
    (TracedStep.run (step runtime (linkedClosure 2)) 2 initial).1 = trace := by
  have valid (pc : Nat) : linkedCall.ValidFor (linkedClosure pc) := by
    intro value listed
    have eq : value = .fn (.local 0 9 0) [] := by simpa [linkedCall] using listed
    subst value
    exact .localFun rfl (by simp)
  exact ⟨valid 1, valid 2, rfl, rfl⟩

private def returnProgram : Program :=
  functionBody #[.control (.ret (.constant .nil))] 0

private def returnFrame : Frame := ⟨⟨0, 0⟩, fun _ => some .nil, [], none⟩

private def returnState (process : Process World) (depth : Nat) : State World :=
  ⟨returnFrame, List.replicate depth ⟨returnFrame, 0, none, none⟩, { process with reds := 0 }⟩

private theorem returnStep (runtime : Runtime World) (process : Process World) (depth : Nat) :
    step runtime returnProgram (returnState process (depth + 1)) =
      .next [] (returnState process depth) := by
  have same : returnFrame.regs.write 0 .nil = returnFrame.regs := by
    funext slot
    simp [RegFile.write, returnFrame]
  change returnValues (returnState process (depth + 1)) [.nil] = _
  simp only [returnValues, returnState, List.replicate_succ, Option.getD_none,
    RegFile.writeMany, same]

/-- A quiet-run bound for the full state space fails even for a sole return
block. Arbitrary pre-existing continuations can unwind without charging
reductions. Intraprocedural bounds need a scope or a separate stack term. -/
theorem unscoped_return_certificate_impossible (runtime : Runtime World) (process : Process World) :
    ¬ Nonempty (PreemptionCertificate (step runtime returnProgram)) := by
  rintro ⟨cert⟩
  let M := reductionMachine (step runtime returnProgram) cert.pointId cert.edges cert.checks
  have path (depth : Nat) : QuietRun M depth (returnState process depth) (returnState process 0) := by
    induction depth with
    | zero => exact .zero (M := M) _
    | succ depth ih => exact .succ ⟨[], returnStep runtime process depth, rfl⟩ ih
  have bounded := cert.bounded (path (cert.rankBound + 1))
  change cert.rankBound + 1 ≤ 0 * (cert.rankBound + 1) + cert.rankBound at bounded
  omega

end BeamcProofs.Opt.FullPassSound.Counterexamples
