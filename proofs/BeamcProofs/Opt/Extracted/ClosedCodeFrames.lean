import Batteries.Tactic.OpenPrivate
import BeamcProofs.Spec.FullMachine

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ClosedCodeRegion

open Spec FullMachine

/-- A frame contains a current address and the handler addresses in its module. -/
structure FrameInside (inside : Point → Prop) (frame : Frame) : Prop where
  point : inside frame.point
  handlers : ∀ handler ∈ frame.handlers, inside ⟨frame.point.modAtom, handler.target⟩

/-- Both the current frame and the saved return frames stay in the region. -/
structure StateInside {World : Type} (inside : Point → Prop) (state : State World) : Prop where
  frame : FrameInside inside state.frame
  callers : ∀ caller ∈ state.stack, FrameInside inside caller.frame
  /-- A protected call's exception edge, recorded on its caller, lands in the region. -/
  edges : ∀ caller ∈ state.stack, ∀ handler, caller.callHandler = some handler →
    inside ⟨caller.frame.point.modAtom, handler.target⟩

def Stays {World : Type} (inside : Point → Prop) : TracedStep (State World) → Prop
  | .next _ state | .blocked _ state => StateInside inside state
  | _ => True

theorem Stays.prepend {World : Type} {inside : Point → Prop}
    {step : TracedStep (State World)} (stays : Stays inside step) (trace : Trace) :
    Stays inside (step.prepend trace) := by
  cases step <;> exact stays

theorem StateInside.jump {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (runtime : Runtime World) {pc : Nat}
    (target : inside ⟨s.frame.point.modAtom, pc⟩) : Stays inside (jump runtime s pc) := by
  unfold FullMachine.jump
  split <;> exact ⟨⟨target, started.frame.handlers⟩, started.callers, started.edges⟩

/-- Only a call that saves a continuation needs its fallthrough address. -/
def ReturnAddressInside (inside : Point → Prop) (point : Point) : CallMode → Prop
  | .tail => True
  | .keep _ | .keepMany _ => inside ⟨point.modAtom, point.pc + 1⟩

private theorem call_stack_inside {inside : Point → Prop}
    {stack : List Continuation} {caller : Continuation}
    (saved : FrameInside inside caller.frame)
    (prior : ∀ cont ∈ stack, FrameInside inside cont.frame) :
    ∀ cont ∈ caller :: stack, FrameInside inside cont.frame := by
  intro cont member
  rcases List.mem_cons.mp member with rfl | previous
  · exact saved
  · exact prior cont previous

theorem StateInside.enterCall {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) {entry : Point} (target : inside entry)
    (args : List FullVal) (mode : CallMode)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    Stays inside (FullMachine.enterCall s entry args mode) := by
  have callee : FrameInside inside ⟨entry, (fun slot => args[slot]?), [], none⟩ := ⟨target, by simp⟩
  have plainEdges (caller : Continuation) (plain : caller.callHandler = none) :
      ∀ cont ∈ caller :: s.stack, ∀ handler, cont.callHandler = some handler →
        inside ⟨cont.frame.point.modAtom, handler.target⟩ := by
    intro cont member handler recorded
    rcases List.mem_cons.mp member with rfl | previous
    · rw [plain] at recorded
      cases recorded
    · exact started.edges cont previous handler recorded
  cases mode with
  | tail => exact ⟨callee, started.callers, started.edges⟩
  | keep dst =>
    exact ⟨callee, call_stack_inside (caller := ⟨s.advance.frame, dst, none, none⟩)
      ⟨returned, started.frame.handlers⟩ started.callers, plainEdges _ rfl⟩
  | keepMany dsts =>
    exact ⟨callee, call_stack_inside (caller := ⟨s.advance.frame, 0, some dsts, none⟩)
      ⟨returned, started.frame.handlers⟩ started.callers, plainEdges _ rfl⟩

theorem StateInside.callLocal {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (runtime : Runtime World) {pc : Nat}
    (target : inside ⟨s.frame.point.modAtom, pc⟩) (args : List FullVal) (mode : CallMode)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    Stays inside (FullMachine.callLocal runtime s pc args mode) := by
  unfold FullMachine.callLocal
  apply Stays.prepend
  refine StateInside.enterCall ?_ target args mode returned
  exact ⟨started.frame, started.callers, started.edges⟩

theorem StateInside.returnValues {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (values : List FullVal) :
    Stays inside (FullMachine.returnValues s values) := by
  unfold FullMachine.returnValues
  split
  · split <;> trivial
  · rename_i caller rest saved
    split
    · have restored := started.callers caller (by
        rw [saved]
        exact List.mem_cons_self)
      refine ⟨⟨restored.point, restored.handlers⟩, fun cont member => started.callers cont ?_,
        fun cont member => started.edges cont ?_⟩
      · rw [saved]
        exact List.mem_cons_of_mem caller member
      · rw [saved]
        exact List.mem_cons_of_mem caller member
    · trivial

private theorem unwind_stays {World : Type} {inside : Point → Prop} (process : Process World)
    (exception : Exception) (frame : Frame) (callers : List Continuation)
    (current : FrameInside inside frame) (saved : ∀ caller ∈ callers, FrameInside inside caller.frame)
    (edges : ∀ caller ∈ callers, ∀ handler, caller.callHandler = some handler →
      inside ⟨caller.frame.point.modAtom, handler.target⟩) :
    Stays inside (unwind process exception frame callers) := by
  rw [unwind.eq_def]
  cases handlers : frame.handlers with
  | cons handler rest =>
    simp only [handlers]
    refine ⟨⟨current.handlers handler ?_, fun h member => current.handlers h ?_⟩, saved, edges⟩
    · rw [handlers]
      exact List.mem_cons_self
    · rw [handlers]
      exact List.mem_cons_of_mem handler member
  | nil =>
    simp only [handlers]
    cases callers with
    | nil => trivial
    | cons caller rest =>
      have restSaved := fun cont member => saved cont (List.mem_cons_of_mem caller member)
      have restEdges := fun cont member => edges cont (List.mem_cons_of_mem caller member)
      cases recorded : caller.callHandler with
      | some handler =>
        simp only [recorded]
        have callerFrame := saved caller List.mem_cons_self
        exact ⟨⟨edges caller List.mem_cons_self handler recorded, callerFrame.handlers⟩,
          restSaved, restEdges⟩
      | none =>
        simp only [recorded]
        exact unwind_stays process exception caller.frame rest
          (saved caller List.mem_cons_self) restSaved restEdges
termination_by callers.length

theorem StateInside.raise {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (exception : Exception) :
    Stays inside (s.raise exception) :=
  unwind_stays s.process exception s.frame s.stack started.frame started.callers started.edges

theorem StateInside.pushHandler {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (slot target : Nat) (kind : HandlerKind)
    (next : inside s.advance.frame.point) (handlerTarget : inside ⟨s.frame.point.modAtom, target⟩) :
    Stays inside (FullMachine.pushHandler s slot target kind) := by
  refine ⟨⟨next, ?_⟩, started.callers, started.edges⟩
  intro handler member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact handlerTarget
  · exact started.frame.handlers handler earlier

section



private theorem pop_stays {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (slot : Nat) (kind : HandlerKind)
    (next : inside s.advance.frame.point) :
    Stays inside (popHandler s slot kind) := by
  unfold popHandler
  split
  · rename_i handler rest handlers
    split
    · refine ⟨⟨next, fun h member => started.frame.handlers h ?_⟩, started.callers, started.edges⟩
      rw [handlers]
      exact List.mem_cons_of_mem handler member
    · trivial
  · trivial

theorem StateInside.tryEnd {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (slot : Nat) (next : inside s.advance.frame.point) :
    Stays inside (FullMachine.tryEnd s slot) := by
  simpa only [FullMachine.tryEnd] using pop_stays started slot .tryHandler next

theorem StateInside.tryCase {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (slot : Nat) (next : inside s.advance.frame.point) :
    Stays inside (FullMachine.tryCase s slot) := by
  unfold FullMachine.tryCase
  split
  · split
    · exact ⟨⟨next, started.frame.handlers⟩, started.callers, started.edges⟩
    · trivial
  · trivial

theorem StateInside.catchEnd {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (runtime : Runtime World) (slot : Nat)
    (next : inside s.advance.frame.point) : Stays inside (FullMachine.catchEnd runtime s slot) := by
  unfold FullMachine.catchEnd
  split
  · split
    · exact ⟨⟨next, started.frame.handlers⟩, started.callers, started.edges⟩
    · trivial
  · exact pop_stays started slot .catchHandler next

end

/-- A receive can retry its resume address, fall through on timeout, or
suspend at the current address with the same checked frames. -/
theorem StateInside.waitTimeout {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (runtime : Runtime World) (resume : Nat) (timeout : FullVal)
    (retry : inside ⟨s.frame.point.modAtom, resume⟩)
    (next : inside s.advance.frame.point) :
    Stays inside (FullMachine.waitTimeout runtime s resume timeout) := by
  unfold FullMachine.waitTimeout
  replace started : StateInside inside (s.fetchSignals runtime) :=
    ⟨started.frame, started.callers, started.edges⟩
  replace retry : inside ⟨(s.fetchSignals runtime).frame.point.modAtom, resume⟩ := retry
  replace next : inside (s.fetchSignals runtime).advance.frame.point := next
  generalize s.fetchSignals runtime = s at started retry next ⊢
  unfold FullMachine.waitTimeoutFetched
  split
  · exact started.raise _
  · split
    · exact started.jump runtime retry
    · split
      · exact ⟨⟨next, started.frame.handlers⟩, started.callers, started.edges⟩
      · dsimp only
        split
        · apply Stays.prepend
          refine StateInside.jump (runtime := runtime) ?_ retry
          exact ⟨started.frame, started.callers, started.edges⟩
        · split
          · exact ⟨⟨next, started.frame.handlers⟩, started.callers, started.edges⟩
          · trivial
        · exact ⟨started.frame, started.callers, started.edges⟩

end BeamcProofs.Opt.Extracted.ClosedCodeRegion
