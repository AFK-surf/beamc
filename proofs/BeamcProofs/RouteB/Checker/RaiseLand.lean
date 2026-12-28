import BeamcProofs.CertCheck.CaughtPos
import BeamcProofs.RouteB.Checker.CutUnwindEntry
import BeamcProofs.RouteB.Checker.RaiseFrom

/-!
# Where an exception lands across frames (STEP-RAISED; LV)

* `StackLand`: every pending call's handler is ahead of its landing (`CaughtPos.LandPos`), and the machine's frames gone
  keep it (`pop`, `lands`); `CutUnwindEntry.NoHandlers` is the case with no handler.
* `held_lands`: so what the frame landed in holds of the exception is what the machine has pending.

The consumer is the rule that admits a call with a handler: the step where a propagation code's `Ret`
returns into the handler's check.
-/

namespace BeamcProofs.RouteB.Checker.RaiseLand

open BeamcProofs.CertCheck.CaughtLink (StackClear)
open BeamcProofs.CertCheck.CaughtPos (LandPos Held)
open BeamcProofs.RouteB.Checker.RaiseFrom
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {code : Program} {g : State World} {e : Exception}

/-- **Every pending call's handler is ahead of its landing**, and no frame has a handler of its own
(`CutUnwindEntry.NoHandlers` once a call may have one). -/
structure StackLand (code : Program) (σs : State World) : Prop where
  frame : σs.frame.handlers = []
  below : ∀ c ∈ σs.stack, c.frame.handlers = [] ∧
    ∀ x, c.callHandler = some x → LandPos code x.kind ⟨c.frame.point.modAtom, x.target⟩

/-- `NoHandlers` is the case with no handler. -/
theorem StackLand.of_noHandlers {σs : State World} (h : CutUnwindEntry.NoHandlers σs) : StackLand code σs :=
  ⟨h.1, fun c hc => ⟨(h.2 c hc).2, fun x hx => by rw [(h.2 c hc).1] at hx; cases hx⟩⟩

/-- It reads the frame's handlers and the stack only. -/
theorem StackLand.keep {s s' : State World} (h : StackLand code s)
    (hh : s.frame.handlers = [] → s'.frame.handlers = []) (hs : s'.stack = s.stack) :
    StackLand code s' :=
  ⟨hh h.frame, by rw [hs]; exact h.below⟩

/-- The state the machine unwinds to keeps it. -/
theorem StackLand.pop (h : StackLand code g) {c : Continuation} {rest : List Continuation} (hs : g.stack = c :: rest) :
    StackLand code (⟨c.frame, rest, g.process⟩ : State World) :=
  ⟨(h.below c (by rw [hs]; exact List.mem_cons_self ..)).1,
    fun c' hc' => h.below c' (by rw [hs]; exact List.mem_cons_of_mem _ hc')⟩

/-- The state landed in keeps it. -/
theorem StackLand.lands (h : StackLand code g) {c : Continuation} {rest : List Continuation} (hs : g.stack = c :: rest)
    (x : Handler) (e : Exception) : StackLand code (⟨landed c x e, rest, g.process⟩ : State World) :=
  ⟨(h.pop hs).frame, (h.pop hs).below⟩

/-- **`Held` where the exception lands**: the machine has it pending, its trace erased. -/
theorem held_lands {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {σt : MachEv.State World}
    (land : StackLand code g) (clear : StackClear g) {c : Continuation} {rest : List Continuation} {x : Handler}
    (hs : g.stack = c :: rest) (hc : c.callHandler = some x) (exc : MachEv.ExcOf arch mabi prog σt e)
    (nil : e.stacktrace = .nil) :
    Held arch mabi prog code (⟨landed c x e, rest, g.process⟩ : State World) σt := by
  have lp := (land.below c (by rw [hs]; exact List.mem_cons_self ..)).2 x hc
  refine ⟨⟨fun a b hab => ?_, fun c' hc' => clear c' (by rw [hs]; exact List.mem_cons_of_mem _ hc')⟩,
    fun a b hab => ?_⟩
  all_goals
    have hab : some (x, e) = some (a, b) := hab
    cases hab
  · exact ⟨exc, nil⟩
  · exact lp

end BeamcProofs.RouteB.Checker.RaiseLand
