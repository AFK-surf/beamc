import BeamcProofs.Spec.FullBeamSpec

/-!
# The source semantics never records a protected call

`Continuation.callHandler` is set only by the SSA reference semantics of a
protected call. A FullBEAM step keeps every saved caller without such a
record, so source unwinding visits exactly the frames it always did.
-/

namespace BeamcProofs.Spec.FullBeam

open FullMachine

variable {World : Type}

theorem exec_plain (runtime : Runtime World) (p : Program) (s : State World) (ins : Instr)
    (plain : Plain s.stack) : PlainResult (exec runtime p s ins) := by
  cases ins with
  | exec op args dsts fail =>
    simp only [exec]
    split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · exact plain
      · rw [PlainResult.prepend]
        split
        · exact plain_jump runtime _ _ plain
        · exact plain_raise { s with process := _ } _ plain
  | jump pc => exact plain_jump runtime s pc plain
  | tryEnter slot target => exact plain_pushHandler s slot target _ plain
  | tryEnd slot => exact plain_tryEnd s slot plain
  | tryCase slot => exact plain_tryCase s slot plain
  | tryCaseEnd arg =>
    simp only [exec]
    split
    · exact plain_raise s _ plain
    · trivial
  | catchEnter slot target => exact plain_pushHandler s slot target _ plain
  | catchEnd slot => exact plain_catchEnd runtime s slot plain
  | raise cls reason stacktrace =>
    simp only [exec]
    split
    · exact plain_raise s _ plain
    · trivial
  | callLocal target args mode =>
    simp only [exec]
    split
    · exact plain_callLocal runtime s target _ mode plain
    · trivial
  | callExt modAtom funAtom args mode =>
    simp only [exec]
    split
    · exact plain_callExt runtime p.exports p.funs s modAtom funAtom _ mode plain
    · trivial
  | callFun funArg args mode =>
    simp only [exec]
    split
    · exact plain_callFun runtime p.exports p.funs s _ _ mode plain
    · trivial
  | apply modArg funArg args mode =>
    simp only [exec]
    split
    · exact plain_apply runtime p.exports p.funs s _ _ _ mode plain
    · trivial
  | waitTimeout resume timeout =>
    simp only [exec]
    split
    · exact plain_waitTimeout runtime s resume _ plain
    · trivial
  | wait resume =>
    simp only [exec]
    exact plain_waitTimeout runtime s resume _ plain
  | redsCheck cost =>
    simp only [exec]
    show Plain (s.charge runtime cost).2.stack
    rw [plain_charge]
    exact plain
  | ret arg =>
    simp only [exec]
    split
    · exact plain_returnValues s _ plain
    · trivial
  | nifStart modAtom funAtom args =>
    simp only [exec, nifTarget]
    split
    · split
      · split
        · exact plain_nifCall runtime s _ _ _ plain
        · trivial
      · trivial
    · exact plain

/-- A FullBEAM step keeps every saved caller free of protected-call records. -/
theorem step_plain (runtime : Runtime World) (p : Program) (s : State World)
    (plain : Plain s.stack) : PlainResult (step runtime p s) := by
  unfold step
  split
  · trivial
  · exact exec_plain runtime p s _ plain

/-- The state after one continuing FullBEAM step from a plain state is plain. -/
theorem next_plain (runtime : Runtime World) (p : Program) {s t : State World} {trace : Trace}
    (plain : Plain s.stack) (run : step runtime p s = .next trace t) : Plain t.stack := by
  have result := step_plain runtime p s plain
  rw [run] at result
  exact result

/-- Finite runs of continuing FullBEAM steps. -/
inductive Reaches (runtime : Runtime World) (p : Program) : State World → State World → Prop
  | refl (s : State World) : Reaches runtime p s s
  | next {s t u : State World} {trace : Trace} :
      step runtime p s = .next trace t → Reaches runtime p t u → Reaches runtime p s u

/-- Every state a FullBEAM run reaches from a plain state is plain. -/
theorem reaches_plain (runtime : Runtime World) (p : Program) {s t : State World}
    (plain : Plain s.stack) (run : Reaches runtime p s t) : Plain t.stack := by
  induction run with
  | refl => exact plain
  | next step _ ih => exact ih (next_plain runtime p plain step)

/-- The initial state has no saved callers. -/
theorem initial_plain (point : Point) (process : Process World) (args : List FullVal) :
    Plain (State.initial point process args).stack := by
  intro saved member
  cases member

end BeamcProofs.Spec.FullBeam
