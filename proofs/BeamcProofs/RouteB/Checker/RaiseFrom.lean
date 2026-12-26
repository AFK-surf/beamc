import BeamcProofs.RouteB.Checker.CutUnwindEntry
import BeamcProofs.CertCheck.CaughtPos

/-!
# The source while the machine unwinds (CUT-WORLD-AHEAD at a raise, STEP-RAISED across frames; LV)

The source unwinds every frame in one step (`FullMachine.unwind`), the machine frame by frame. So the source waits at its
raise while the machine's frames go, and `RaisesFrom σs pre e g` says what is left of that step once some of them are gone:
it is the unwinding of `e` from `g`, the state whose frame and stack are those the machine still has and whose process is
the raise's. `g` is what `StackK` and `WorldAhead.Ahead` are to be said of while the machine unwinds (`CutUnwind.unwW`
says neither: until a call with a handler is admitted, no compiled code of the run is returned to).

* `RaisesFrom.pop`: the machine's `Ret` past a call without a handler: `g` loses its frame, the source stays.
* `RaisesFrom.lands`: at a call with a handler the source's one step lands there.
* `RaisesFrom.ends`: past the last frame it ends the run.
* `StackLand`: every pending call's handler is ahead of its landing (`CaughtPos.LandPos`), so the frame landed in is too
  (`held_lands`).
-/

namespace BeamcProofs.RouteB.Checker.RaiseFrom

open BeamcProofs.CertCheck.CaughtLink (StackClear)
open BeamcProofs.CertCheck.CaughtPos (LandPos Held)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim
open BeamcProofs.Top

variable {World : Type}

/-! ## What is left of the source's step -/

/-- **The source's next step is the unwinding of `e` from `g`**, after the events `pre`. -/
structure RaisesFrom (runtime : Runtime World) (code : Program) (σs : State World) (pre : Trace) (e : Exception)
    (g : State World) : Prop where
  step : low runtime code σs = (unwind g.process e g.frame g.stack).prepend pre
  clear : g.frame.handlers = []

variable {runtime : Runtime World} {code : Program} {σs g : State World} {pre : Trace} {e : Exception}

/-- **Past a call without a handler** the source stays, and what is left is the unwinding from the caller. -/
theorem RaisesFrom.pop (h : RaisesFrom runtime code σs pre e g) {c : Continuation} {rest : List Continuation}
    (hs : g.stack = c :: rest) (hc : c.callHandler = none) (hf : c.frame.handlers = []) :
    RaisesFrom runtime code σs pre e ⟨c.frame, rest, g.process⟩ := by
  refine ⟨?_, hf⟩
  rw [h.step, hs, unwind.eq_def]
  simp only [h.clear, hc]

/-- The frame an exception lands in, at the handler `x` of its call. -/
def landed (c : Continuation) (x : Handler) (e : Exception) : Frame :=
  { c.frame with point := { c.frame.point with pc := x.target }, caught := some (x, e) }

/-- **At a call with a handler** the source's step lands there. -/
theorem RaisesFrom.lands (h : RaisesFrom runtime code σs pre e g) {c : Continuation} {rest : List Continuation}
    {x : Handler} (hs : g.stack = c :: rest) (hc : c.callHandler = some x) :
    low runtime code σs = .next pre ⟨landed c x e, rest, g.process⟩ := by
  rw [h.step, hs, unwind.eq_def]
  simp only [h.clear, hc, TracedStep.prepend, List.append_nil, landed]

/-- **Past the last frame** the source's step ends the run. -/
theorem RaisesFrom.ends (h : RaisesFrom runtime code σs pre e g) (hs : g.stack = []) :
    stepEnds (low runtime code) σs (pre ++ [.evExit e]) (.exited e) := by
  show low runtime code σs = _
  rw [h.step, hs, unwind.eq_def]
  simp only [h.clear, TracedStep.prepend]

/-- **A lowered `Raise`** unwinds from its own state. -/
theorem raisesFrom_raise {cls : ExcClass} {reason : Operand}
    (row : (code.blocks σs.frame.point.modAtom)[σs.frame.point.pc]? =
      some (.control (.throwException cls reason (.constant .nil))))
    {x : FullVal} (defined : reason.read σs.frame.regs = some x) (clear : σs.frame.handlers = []) :
    RaisesFrom runtime code σs [] ⟨cls, x, .nil⟩ σs := by
  refine ⟨?_, clear⟩
  have hnil : (Operand.constant FullVal.nil).read σs.frame.regs = some .nil := rfl
  have hstep : FullSsa.step runtime code σs = unwind σs.process ⟨cls, x, .nil⟩ σs.frame σs.stack := by
    simp only [FullSsa.step, State.currentModule, row, exec, execTerm, defined, hnil, State.raise]
  show resumeStep (FullSsa.step runtime code) σs = _
  unfold resumeStep
  rw [hstep]
  generalize hu : unwind σs.process ⟨cls, x, .nil⟩ σs.frame σs.stack = r
  cases r with
  | next tr s => rfl
  | done tr v => rfl
  | stuck => rfl
  | blocked tr s => exact absurd hu (unwind_not_blocked _ _)
where
  /-- Unwinding never suspends. -/
  unwind_not_blocked {pr : Process World} {exc : Exception} {tr : Trace} {s : State World} :
      ∀ (stack : List Continuation) (frame : Frame), unwind pr exc frame stack ≠ .blocked tr s
    | [], frame => by
      rw [unwind.eq_def]
      cases frame.handlers <;> simp
    | c :: rest, frame => by
      rw [unwind.eq_def]
      cases frame.handlers with
      | cons _ _ => simp
      | nil =>
        cases hc : c.callHandler with
        | some x => simp [hc]
        | none =>
          simp only [hc]
          exact unwind_not_blocked rest c.frame

/-! ## The handlers of the pending calls -/

/-- **Every pending call's handler is ahead of its landing**, and no frame has a handler of its own
(`CutUnwindEntry.NoHandlers` once a call may have one). -/
structure StackLand (code : Program) (σs : State World) : Prop where
  frame : σs.frame.handlers = []
  below : ∀ c ∈ σs.stack, c.frame.handlers = [] ∧
    ∀ x, c.callHandler = some x → LandPos code x.kind ⟨c.frame.point.modAtom, x.target⟩

/-- `NoHandlers` is the case with no handler. -/
theorem StackLand.of_noHandlers (h : CutUnwindEntry.NoHandlers σs) : StackLand code σs :=
  ⟨h.1, fun c hc => ⟨(h.2 c hc).2, fun x hx => by rw [(h.2 c hc).1] at hx; cases hx⟩⟩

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

end BeamcProofs.RouteB.Checker.RaiseFrom
