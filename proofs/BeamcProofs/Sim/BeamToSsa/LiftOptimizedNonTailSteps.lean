import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open LiftOptimized (reachable_index)
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

def external : Exports := fun _ _ _ => .undefined

private theorem before_exists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (core atoms) external).isSome = true := by with_unfolding_all rfl

private theorem merged_exists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (mergedCore atoms) external).isSome = true := by with_unfolding_all rfl

private theorem compacted_exists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (compactedCore atoms) external).isSome = true := by with_unfolding_all rfl

def before (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (core atoms) external).get (before_exists atoms)

def merged (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (mergedCore atoms) external).get (merged_exists atoms)

def compacted (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (compactedCore atoms) external).get (compacted_exists atoms)

theorem before_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (core atoms) external = some (before atoms) := (Option.some_get _).symm

theorem merged_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (mergedCore atoms) external = some (merged atoms) := (Option.some_get _).symm

theorem compacted_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (compactedCore atoms) external = some (compacted atoms) := (Option.some_get _).symm

private theorem external_export {p : ssa.SsaProgram} {code : FullSsa.Program}
    (projected : CoreToFullSsa.program p external = some code) {m n arity : Nat}
    (absent : (CoreToFullSsa.programLink p).exportId m n arity = none) :
    code.exports m n arity = .undefined := by
  unfold CoreToFullSsa.program at projected
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp projected
  obtain rfl := Option.some.inj result.symm
  simp only [absent, external]

private theorem exports_shape (atoms : alloc.vec.Vec String) (m n arity : Nat) :
    let exported : Export := if m = 31 ∧ n = 32 ∧ arity = 1 then .function 0 else .undefined
    (before atoms).exports m n arity = exported ∧ (merged atoms).exports m n arity = exported ∧
      (compacted atoms).exports m n arity = exported := by
  dsimp only
  by_cases key : m = 31 ∧ n = 32 ∧ arity = 1
  · obtain ⟨rfl, rfl, rfl⟩ := key
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · have missing : ¬ ((31#u32).val = m ∧ (32#u32).val = n ∧ (1#u32).val = arity) :=
      fun ⟨hm, hn, ha⟩ => key ⟨hm.symm, hn.symm, ha.symm⟩
    have absent : (CoreToFullSsa.programLink (core atoms)).exportId m n arity = none := by
      rw [CoreToFullSsa.programLink_exportId]
      rw [show (core atoms).exports.val = [(31#u32, 32#u32, 1#u32, 0#u32)] from rfl]
      simp only [List.findSome?_cons, ite_eq_right missing, List.findSome?_nil]
    simp only [key, ↓reduceIte]
    exact ⟨external_export (before_projected atoms) absent,
      external_export (merged_projected atoms) absent, external_export (compacted_projected atoms) absent⟩

theorem call_entry (atoms : alloc.vec.Vec String) (call : ExportedCall) :
    call.entry (merged atoms) = call.entry (before atoms) ∧
      call.entry (compacted atoms) = call.entry (merged atoms) := by
  obtain ⟨b, m, c⟩ := exports_shape atoms call.modAtom call.funAtom call.args.length
  simp only [ExportedCall.entry, b, m, c, and_self]

theorem entry_shape (atoms : alloc.vec.Vec String) {call : ExportedCall} {p : Point}
    (entry : call.entry (before atoms) = some p) :
    ∃ value, p = ⟨31, 0⟩ ∧ call.args = [value] := by
  unfold ExportedCall.entry at entry
  rw [(exports_shape atoms call.modAtom call.funAtom call.args.length).1] at entry
  split at entry
  · by_cases key : call.modAtom = 31 ∧ call.funAtom = 32 ∧ call.args.length = 1
    · rw [ite_eq_left key] at entry
      obtain ⟨value, args⟩ := List.length_eq_one_iff.mp key.2.2
      obtain rfl := Option.some.inj entry.symm
      exact ⟨value, by rw [key.1], args⟩
    · rw [ite_eq_right key] at entry
      cases entry
  · cases entry

def passed : FullVal := .int 27

private def combined (value : FullVal) : FullVal :=
  match value with
  | .int n => .int (n + 27)
  | _ => .nil

def start (process : Process World) (value : FullVal) : State World :=
  State.initial ⟨31, 0⟩ process [value]

private def callerChecked (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  ((start process value).charge runtime 1).2.advance

private def callerBody (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := callerChecked runtime process value
  (s.withRegs (s.frame.regs.write 2 value)).atPc 2

private def callSite (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := callerBody runtime process value
  s.advance.withRegs (s.frame.regs.write 4 passed)

def saved (runtime : Runtime World) (process : Process World) (value : FullVal) : Continuation :=
  ⟨(callSite runtime process value).advance.frame, 0, some [5], none⟩

private def calleeStart (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  LiftMixed.afterCall ((callSite runtime process value).charge runtime 1).2 ⟨31, 6⟩ [passed] (.keepMany [5])

def calleeChecked (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  ((calleeStart runtime process value).charge runtime 1).2.advance

def calleeBody (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := calleeChecked runtime process value
  s.advance.withRegs (s.frame.regs.write 2 passed)

def resumed (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let frame := (saved runtime process value).frame
  ⟨{ frame with regs := frame.regs.write 5 passed }, [], (calleeChecked runtime process value).process⟩

def summed (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := resumed runtime process value
  s.advance.withRegs (s.frame.regs.write 6 (combined value))

def pathState (joined : Bool) (runtime : Runtime World) (process : Process World) (value : FullVal) :
    Nat → State World
  | 0 => start process value
  | 1 => callerChecked runtime process value
  | 2 => callerBody runtime process value
  | 3 => callSite runtime process value
  | 4 => calleeStart runtime process value
  | 5 => calleeChecked runtime process value
  | 6 => if joined then resumed runtime process value else calleeBody runtime process value
  | 7 => if joined then summed runtime process value else resumed runtime process value
  | _ => summed runtime process value

private def pathEvents (runtime : Runtime World) (process : Process World) (value : FullVal) : Nat → Trace
  | 0 => ((start process value).charge runtime 1).1
  | 3 => ((callSite runtime process value).charge runtime 1).1
  | 4 => ((calleeStart runtime process value).charge runtime 1).1
  | _ => []

private def inputEdge : FullSsa.Edge := ⟨2, [(2, .param 1)]⟩
private def calleeEdge : FullSsa.Edge := ⟨8, [(2, .param 1)]⟩
def addition : FullSsa.PrimBlock := ⟨.add, [.param 3, .param 6], [6], none⟩

def rows (joined : Bool) : Nat → FullSsa.Block
  | 0 | 6 => .control (.checkReductions 1)
  | 1 => .control (.condBr (.constant (.bool true)) inputEdge inputEdge)
  | 2 => .prim ⟨.move, [.constant passed], [4], none⟩
  | 3 => .control (.callDirect 6 [.param 5] (.keepMany [5]))
  | 4 => .prim addition
  | 5 => .control (.retMany [.param 7])
  | 7 => if joined then .control (.retMany [.param 1])
      else .control (.condBr (.constant (.bool true)) calleeEdge calleeEdge)
  | _ => .control (.retMany [.param 3])

def CodeRows (code : FullSsa.Program) (joined : Bool) : Prop :=
  ∀ i < (if joined then 8 else 9), (code.blocks 31)[i]? = some (rows joined i)

theorem before_rows (atoms : alloc.vec.Vec String) : CodeRows (before atoms) false := by
  intro i inside
  change i < 9 at inside
  interval_cases i <;> with_unfolding_all rfl

theorem merged_rows (atoms : alloc.vec.Vec String) : CodeRows (merged atoms) true := by
  intro i inside
  change i < 8 at inside
  interval_cases i <;> with_unfolding_all rfl

theorem compacted_rows (atoms : alloc.vec.Vec String) : CodeRows (compacted atoms) true := by
  intro i inside
  change i < 8 at inside
  interval_cases i <;> with_unfolding_all rfl

def pc (joined : Bool) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | 6 => if joined then 4 else 8
  | 7 => if joined then 5 else 4
  | _ => 5

def addIndex (joined : Bool) : Nat := if joined then 6 else 7

theorem path_point (joined : Bool) (runtime : Runtime World) (process : Process World)
    (value : FullVal) (i : Nat) (inside : i ≤ addIndex joined + 1) :
    (pathState joined runtime process value i).frame.point = ⟨31, pc joined i⟩ := by
  cases joined
  · change i ≤ 8 at inside
    interval_cases i <;> with_unfolding_all rfl
  · change i ≤ 7 at inside
    interval_cases i <;> with_unfolding_all rfl

theorem code_at {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal)
    (i : Nat) (inside : i ≤ addIndex joined + 1) :
    CoreToFullSsa.codeAt code (pathState joined runtime process value i) = some (rows joined (pc joined i)) := by
  unfold CoreToFullSsa.codeAt
  change (code.blocks (pathState joined runtime process value i).frame.point.modAtom)[(pathState joined runtime process value i).frame.point.pc]? = _
  rw [path_point joined runtime process value i inside]
  apply rowsAt
  cases joined
  · change i ≤ 8 at inside
    interval_cases i <;> decide
  · change i ≤ 7 at inside
    interval_cases i <;> decide

private theorem prefix_step {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ∀ i < addIndex joined, FullSsa.step runtime code (pathState joined runtime process value i) =
      .next (pathEvents runtime process value i) (pathState joined runtime process value (i + 1)) := by
  intro i inside
  have fetched := code_at rowsAt runtime process value i (by omega)
  with_unfolding_all change (match CoreToFullSsa.codeAt code (pathState joined runtime process value i) with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime code (pathState joined runtime process value i) block) = _
  rw [fetched]
  cases joined <;> dsimp [addIndex] at inside <;> interval_cases i
  all_goals
    first
    | with_unfolding_all rfl
    | change TracedStep.next (_ ++ []) _ = _
      rw [List.append_nil]
      with_unfolding_all rfl

theorem add_fetch {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    CoreToFullSsa.codeAt code (resumed runtime process value) = some (.prim addition) :=
  rowsAt 4 (by cases joined <;> decide)

theorem return_fetch {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    CoreToFullSsa.codeAt code (summed runtime process value) = some (.control (.retMany [.param 7])) :=
  rowsAt 5 (by cases joined <;> decide)

private theorem add_step {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (n : Int) :
    FullSsa.step runtime code (resumed runtime process (.int n)) =
      .next [] (summed runtime process (.int n)) := by
  with_unfolding_all change (match CoreToFullSsa.codeAt code (resumed runtime process (.int n)) with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime code (resumed runtime process (.int n)) block) = _
  rw [add_fetch rowsAt runtime process (.int n)]
  with_unfolding_all rfl

def badarith : Exception := ⟨.error, .atom atomBadarith, .nil⟩

private theorem add_exit {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal)
    (other : ∀ n, value ≠ .int n) :
    FullSsa.step runtime code (resumed runtime process value) = .done [.evExit badarith] (.exited badarith) := by
  with_unfolding_all change (match CoreToFullSsa.codeAt code (resumed runtime process value) with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime code (resumed runtime process value) block) = _
  rw [add_fetch rowsAt runtime process value]
  cases value <;> first | exact (other _ rfl).elim | with_unfolding_all rfl

private theorem return_step {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    FullSsa.step runtime code (summed runtime process value) =
      .done [.evReturn (combined value)] (.returned (combined value)) := by
  with_unfolding_all change (match CoreToFullSsa.codeAt code (summed runtime process value) with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime code (summed runtime process value) block) = _
  rw [return_fetch rowsAt runtime process value]
  with_unfolding_all rfl

theorem terminal_path {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ∃ last ≤ addIndex joined + 1,
      (∀ i < last, ∃ trace, FullSsa.step runtime code (pathState joined runtime process value i) =
        .next trace (pathState joined runtime process value (i + 1))) ∧
      ∃ trace final, FullSsa.step runtime code (pathState joined runtime process value last) =
        .done trace final := by
  by_cases numeric : ∃ n, value = .int n
  · obtain ⟨n, rfl⟩ := numeric
    refine ⟨addIndex joined + 1, le_rfl, ?_, [.evReturn (combined (.int n))], .returned (combined (.int n)), ?_⟩
    · intro i inside
      by_cases early : i < addIndex joined
      · exact ⟨_, prefix_step rowsAt runtime process (.int n) i early⟩
      · obtain rfl : i = addIndex joined := by omega
        exact ⟨[], by cases joined <;> exact add_step rowsAt runtime process n⟩
    · cases joined <;> exact return_step rowsAt runtime process (.int n)
  · exact ⟨addIndex joined, by omega, fun i h => ⟨_, prefix_step rowsAt runtime process value i h⟩,
      [.evExit badarith], .exited badarith, by cases joined <;> exact add_exit rowsAt runtime process value (fun n eq => numeric ⟨n, eq⟩)⟩

theorem reach_path {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) {s : State World}
    (reached : ProgramSimulation.Reachable (FullSsa.step runtime code) (start process value) s) :
    ∃ i, i ≤ addIndex joined + 1 ∧ s = pathState joined runtime process value i := by
  obtain ⟨last, bound, next, terminal⟩ := terminal_path rowsAt runtime process value
  obtain ⟨i, _, inside, loc⟩ := reachable_index next terminal (Nat.zero_le last) reached
  exact ⟨i, inside.trans bound, loc⟩

theorem before_steps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (n : Int) :
    (∀ i < 8, FullSsa.step runtime (before atoms) (pathState false runtime process (.int n) i) =
      .next (pathEvents runtime process (.int n) i) (pathState false runtime process (.int n) (i + 1))) ∧
    FullSsa.step runtime (before atoms) (pathState false runtime process (.int n) 8) =
      .done [.evReturn (.int (n + 27))] (.returned (.int (n + 27))) := by
  refine ⟨?_, return_step (before_rows atoms) runtime process (.int n)⟩
  intro i inside
  by_cases early : i < 7
  · exact prefix_step (before_rows atoms) runtime process (.int n) i early
  · obtain rfl : i = 7 := by omega
    exact add_step (before_rows atoms) runtime process n

theorem compacted_steps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (n : Int) :
    (∀ i < 7, FullSsa.step runtime (compacted atoms) (pathState true runtime process (.int n) i) =
      .next (pathEvents runtime process (.int n) i) (pathState true runtime process (.int n) (i + 1))) ∧
    FullSsa.step runtime (compacted atoms) (pathState true runtime process (.int n) 7) =
      .done [.evReturn (.int (n + 27))] (.returned (.int (n + 27))) := by
  refine ⟨?_, return_step (compacted_rows atoms) runtime process (.int n)⟩
  intro i inside
  by_cases early : i < 6
  · exact prefix_step (compacted_rows atoms) runtime process (.int n) i early
  · obtain rfl : i = 6 := by omega
    exact add_step (compacted_rows atoms) runtime process n

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
