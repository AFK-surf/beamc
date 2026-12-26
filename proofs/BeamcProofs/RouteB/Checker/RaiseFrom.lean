import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.Spec.FullSsaFrame

/-!
# The source while the machine unwinds (CUT-WORLD-AHEAD at a raise, STEP-RAISED across frames; LV)

The source unwinds every frame in one step (`FullMachine.unwind`), the machine frame by frame. So the source waits at its
raise while the machine's frames go, and `RaisesFrom σs pre e g` says what is left of that step once some of them are gone:
it is the unwinding of `e` from `g`, the state whose frame and stack are those the machine still has and whose process is
the raise's. `g` is what the stack relation is said of while the machine unwinds (`CutWhole.UnwStacked`).

* `RaisesFrom.pop`: the machine's `Ret` past a call without a handler: `g` loses its frame, the source stays.
* `RaisesFrom.lands`: at a call with a handler the source's one step lands there.
* `RaisesFrom.ends`: past the last frame it ends the run.
* `raisesFrom_raise`: a lowered `Raise` unwinds from its own state. A builtin's is `BifRaise.raised_from`.
-/

namespace BeamcProofs.RouteB.Checker.RaiseFrom

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Spec.FullSsa.Frame (tprepend_nil)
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

/-- Unwinding never suspends. -/
theorem unwind_not_blocked {pr : Process World} {exc : Exception} {tr : Trace} {s : State World} :
    ∀ (stack : List Continuation) (frame : Frame), unwind pr exc frame stack ≠ .blocked tr s
  | [], frame => by
    rw [unwind.eq_def]
    cases hf : frame.handlers <;> simp [hf]
  | c :: rest, frame => by
    rw [unwind.eq_def]
    cases hf : frame.handlers with
    | cons _ _ => simp [hf]
    | nil =>
      cases hc : c.callHandler with
      | some x => simp [hf, hc]
      | none =>
        simp only [hf, hc]
        exact unwind_not_blocked rest c.frame

/-- **A step that unwinds is the resumed step**: it never suspends. -/
theorem low_of_unwind {σ : State World} {pr : Process World}
    (h : FullSsa.step runtime code σ = (unwind pr e σ.frame σ.stack).prepend pre) (clear : σ.frame.handlers = []) :
    RaisesFrom runtime code σ pre e { σ with process := pr } := by
  refine ⟨?_, clear⟩
  show resumeStep (FullSsa.step runtime code) σ = _
  unfold resumeStep
  rw [h]
  show _ = (unwind pr e σ.frame σ.stack).prepend pre
  generalize hu : unwind pr e σ.frame σ.stack = r
  cases r with
  | next tr s => rfl
  | done tr v => rfl
  | stuck => rfl
  | blocked tr s => exact absurd hu (unwind_not_blocked _ _)

/-- **A lowered `Raise`** unwinds from its own state. -/
theorem raisesFrom_raise {cls : ExcClass} {reason : Operand}
    (row : (code.blocks σs.frame.point.modAtom)[σs.frame.point.pc]? =
      some (.control (.throwException cls reason (.constant .nil))))
    {x : FullVal} (defined : reason.read σs.frame.regs = some x) (clear : σs.frame.handlers = []) :
    RaisesFrom runtime code σs [] ⟨cls, x, .nil⟩ σs := by
  have hnil : (Operand.constant FullVal.nil).read σs.frame.regs = some .nil := rfl
  refine low_of_unwind (pr := σs.process) ?_ clear
  rw [tprepend_nil]
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, defined, hnil, State.raise]

end BeamcProofs.RouteB.Checker.RaiseFrom
