import BeamcProofs.Sim.BeamToSsa.LiftReceiveTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Spec FullMachine

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- What the wait after the two looks of the scan (`recvMarkerReserve`, `loopRec`) brings. -/
inductive Scenario where
  | blocked
  | timedOut
  | arrived (first : FullVal)

/-- The looks made, up to the wait's, and what that one brings. -/
abbrev World := Nat × Scenario

def receiver : EntityId := Receive.receiver

def runtime : Runtime World where
  atoms := Receive.runtime.atoms
  tryClauseAtom := Receive.runtime.tryClauseAtom
  exceptionExitAtom := Receive.runtime.exceptionExitAtom
  infinityAtom := Receive.runtime.infinityAtom
  timeoutValueAtom := Receive.runtime.timeoutValueAtom
  allAtom := Receive.runtime.allAtom
  invokeBif := fun world _ => (.returned .nil, world)
  send := fun world _ _ value => (.returned value, world)
  look := fun (looks, scenario) _ => match looks with
    | 0 => some ([], (1, scenario))
    | 1 => some ([], (2, scenario))
    | 2 => match scenario with
      | .arrived first => some ([(false, first), (false, .int 7)], (3, scenario))
      | _ => some ([], (2, scenario))
    | looks => some ([], (looks, scenario))
  expired := fun (_, scenario) _ _ => match scenario with
    | .timedOut => true
    | _ => false

def old : Message := ⟨0, false, .int 7⟩
def initialMailbox : Mailbox := ({} : Mailbox).enqueue false old.value

def initial (pc : Nat) (input : FullVal) (scenario : Scenario) : State World :=
  State.initial ⟨31, pc⟩ ⟨receiver, 40, #[], initialMailbox, (0, scenario)⟩ [input]

def referenceOf : FullVal → Option EntityId
  | .ref reference => some reference
  | _ => none

def atMarker : Mailbox :=
  { initialMailbox with nextMarker := 1, priorityCursor := 1, ordinaryCursor := 1 }

/-- The mailbox of the wait: the scan from the marker found no more. -/
def atWait : Mailbox := atMarker.setPeeked none

def afterExpiry : Mailbox := atMarker.reset

def afterRemoval (first : FullVal) : Mailbox :=
  { afterExpiry with
    nextMessage := 3
    messages := [old, if first.exactEq (.int 7) then ⟨2, false, .int 7⟩ else ⟨1, false, first⟩] }

def beforeMarker : Mailbox :=
  { initialMailbox with nextMarker := 1, markers := [⟨0, 1, none⟩] }

def unmarkedRemoval : Mailbox := { beforeMarker with messages := [] }

abbrev Step := State World → TracedStep (State World)

def Returns (step : Step) (start : State World) (fuel : Nat) (trace : Trace)
    (value : FullVal) (mailbox : Mailbox) : Prop :=
  ∃ state, TracedStep.run step fuel start = (trace, some (.inr state)) ∧
    state.process.mailbox = mailbox ∧
    step state = .done [.evReturn value] (.returned value)

def Suspends (step : Step) (start : State World) (fuel pc : Nat) : Prop :=
  ∃ state, TracedStep.run step fuel start = ([], some (.inr state)) ∧
    state.frame.point = ⟨31, pc⟩ ∧ state.process.mailbox = atWait ∧
    step state = .blocked [.evYield] state ∧
    ∀ first, ∃ awakened,
      step { state with process := { state.process with world := (2, .arrived first) } } =
        .next [.evYield] awakened ∧
      awakened.frame.point = ⟨31, 7⟩ ∧
      awakened.process.mailbox = (atMarker.enqueue false first).enqueue false (.int 7)

theorem eval_reserve (m : Nat) (pid : EntityId) (reds : Nat) (heap : FullHeap) (scenario : Scenario) :
    Prim.eval runtime m ⟨pid, reds, heap, initialMailbox, (0, scenario)⟩ .recvMarkerReserve [] =
      .values [.int 0] ⟨pid, reds, heap, beforeMarker, (1, scenario)⟩ := by
  with_unfolding_all rfl

theorem reference_of_ref (ref : EntityId) : referenceOf (.ref ref) = some ref := rfl

theorem exact_match : (FullVal.int 7).exactEq (.int 7) = true := by
  simp [FullVal.exactEq]

theorem eval_bind (m : Nat) (p : Process World) (value : FullVal) :
    Prim.eval runtime m p .recvMarkerBind [.int 0, value] =
      .values [] { p with mailbox := match referenceOf value with
        | some reference => p.mailbox.bind 0 reference
        | none => p.mailbox } := by
  cases value <;> rfl

theorem eval_use (m : Nat) (p : Process World) (value : FullVal) :
    Prim.eval runtime m p .recvMarkerUse [value] =
      .values [] { p with mailbox := match referenceOf value with
        | some reference => p.mailbox.useMarker reference
        | none => p.mailbox } := by
  cases value <;> rfl

theorem eval_clear (m : Nat) (p : Process World) (value : FullVal) :
    Prim.eval runtime m p .recvMarkerClear [value] =
      .values [] { p with mailbox := match referenceOf value with
        | some reference => p.mailbox.clearMarker reference
        | none => p.mailbox } := by
  cases value <;> rfl

private theorem same_reference (ref : EntityId) : (ref == ref) = true := by
  cases ref with
  | mk node creation id serial =>
    change ((node == node) && ((creation == creation) && ((id == id) && (serial == serial)))) = true
    simp

theorem use_reserved (ref : EntityId) :
    (beforeMarker.bind 0 ref).useMarker ref = { atMarker with markers := [⟨0, 1, some ref⟩] } := by
  simp [beforeMarker, atMarker, Mailbox.bind, Mailbox.useMarker, same_reference, initialMailbox, Mailbox.enqueue]

theorem clear_reserved (ref : EntityId) :
    ({ atMarker with markers := [⟨0, 1, some ref⟩] } : Mailbox).clearMarker ref = atMarker := by
  simp [Mailbox.clearMarker, same_reference, atMarker, initialMailbox, Mailbox.enqueue]

theorem eval_exact (m : Nat) (p : Process World) (value : FullVal) :
    Prim.eval runtime m p .requireExact [value, .int 7] =
      if value.exactEq (.int 7) then .values [] p else .failed badarg p := rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
