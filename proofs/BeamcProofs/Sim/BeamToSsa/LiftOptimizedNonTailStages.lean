import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open LiftOptimized (reachable_index single_merge_history)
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

private theorem merged_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (mergedCore atoms) external = some (merged atoms) := (Option.some_get _).symm

private theorem compacted_projected (atoms : alloc.vec.Vec String) :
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

private theorem call_entry (atoms : alloc.vec.Vec String) (call : ExportedCall) :
    call.entry (merged atoms) = call.entry (before atoms) ∧
      call.entry (compacted atoms) = call.entry (merged atoms) := by
  obtain ⟨b, m, c⟩ := exports_shape atoms call.modAtom call.funAtom call.args.length
  simp only [ExportedCall.entry, b, m, c, and_self]

private theorem entry_shape (atoms : alloc.vec.Vec String) {call : ExportedCall} {p : Point}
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

private def passed : FullVal := .int 27

private def combined (value : FullVal) : FullVal :=
  match value with
  | .int n => .int (n + 27)
  | _ => .nil

private def start (process : Process World) (value : FullVal) : State World :=
  State.initial ⟨31, 0⟩ process [value]

private def callerChecked (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  ((start process value).charge runtime 1).2.advance

private def callerBody (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := callerChecked runtime process value
  (s.withRegs (s.frame.regs.write 2 value)).atPc 2

private def callSite (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := callerBody runtime process value
  s.advance.withRegs (s.frame.regs.write 4 passed)

private def saved (runtime : Runtime World) (process : Process World) (value : FullVal) : Continuation :=
  ⟨(callSite runtime process value).advance.frame, 0, some [5]⟩

private def calleeStart (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  LiftMixed.afterCall ((callSite runtime process value).charge runtime 1).2 ⟨31, 6⟩ [passed] (.keepMany [5])

private def calleeChecked (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  ((calleeStart runtime process value).charge runtime 1).2.advance

private def calleeBody (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let s := calleeChecked runtime process value
  s.advance.withRegs (s.frame.regs.write 2 passed)

private def resumed (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
  let frame := (saved runtime process value).frame
  ⟨{ frame with regs := frame.regs.write 5 passed }, [], (calleeChecked runtime process value).process⟩

private def summed (runtime : Runtime World) (process : Process World) (value : FullVal) : State World :=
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
private def addition : FullSsa.PrimBlock := ⟨.add, [.param 3, .param 6], [6], none⟩

private def rows (joined : Bool) : Nat → FullSsa.Block
  | 0 | 6 => .control (.checkReductions 1)
  | 1 => .control (.condBr (.constant (.bool true)) inputEdge inputEdge)
  | 2 => .prim ⟨.move, [.constant passed], [4], none⟩
  | 3 => .control (.callDirect 6 [.param 5] (.keepMany [5]))
  | 4 => .prim addition
  | 5 => .control (.retMany [.param 7])
  | 7 => if joined then .control (.retMany [.param 1])
      else .control (.condBr (.constant (.bool true)) calleeEdge calleeEdge)
  | _ => .control (.retMany [.param 3])

private def CodeRows (code : FullSsa.Program) (joined : Bool) : Prop :=
  ∀ i < (if joined then 8 else 9), (code.blocks 31)[i]? = some (rows joined i)

private theorem before_rows (atoms : alloc.vec.Vec String) : CodeRows (before atoms) false := by
  intro i inside
  change i < 9 at inside
  interval_cases i <;> with_unfolding_all rfl

private theorem merged_rows (atoms : alloc.vec.Vec String) : CodeRows (merged atoms) true := by
  intro i inside
  change i < 8 at inside
  interval_cases i <;> with_unfolding_all rfl

private theorem compacted_rows (atoms : alloc.vec.Vec String) : CodeRows (compacted atoms) true := by
  intro i inside
  change i < 8 at inside
  interval_cases i <;> with_unfolding_all rfl

private def pc (joined : Bool) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | 6 => if joined then 4 else 8
  | 7 => if joined then 5 else 4
  | _ => 5

private def addIndex (joined : Bool) : Nat := if joined then 6 else 7

private theorem path_point (joined : Bool) (runtime : Runtime World) (process : Process World)
    (value : FullVal) (i : Nat) (inside : i ≤ addIndex joined + 1) :
    (pathState joined runtime process value i).frame.point = ⟨31, pc joined i⟩ := by
  cases joined
  · change i ≤ 8 at inside
    interval_cases i <;> with_unfolding_all rfl
  · change i ≤ 7 at inside
    interval_cases i <;> with_unfolding_all rfl

private theorem code_at {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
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

private theorem add_fetch {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    CoreToFullSsa.codeAt code (resumed runtime process value) = some (.prim addition) :=
  rowsAt 4 (by cases joined <;> decide)

private theorem return_fetch {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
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

private def badarith : Exception := ⟨.error, .atom atomBadarith, .nil⟩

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

private theorem reach_path {code : FullSsa.Program} {joined : Bool} (rowsAt : CodeRows code joined)
    (runtime : Runtime World) (process : Process World) (value : FullVal) {s : State World}
    (reached : ProgramSimulation.Reachable (FullSsa.step runtime code) (start process value) s) :
    ∃ i, i ≤ addIndex joined + 1 ∧ s = pathState joined runtime process value i := by
  by_cases numeric : ∃ n, value = .int n
  · obtain ⟨n, rfl⟩ := numeric
    have next i (inside : i < addIndex joined + 1) :
        ∃ trace, FullSsa.step runtime code (pathState joined runtime process (.int n) i) =
          .next trace (pathState joined runtime process (.int n) (i + 1)) := by
      by_cases early : i < addIndex joined
      · exact ⟨_, prefix_step rowsAt runtime process (.int n) i early⟩
      · obtain rfl : i = addIndex joined := by omega
        exact ⟨[], by cases joined <;> exact add_step rowsAt runtime process n⟩
    have terminal : FullSsa.step runtime code (pathState joined runtime process (.int n) (addIndex joined + 1)) =
        .done [.evReturn (combined (.int n))] (.returned (combined (.int n))) := by
      cases joined <;> exact return_step rowsAt runtime process (.int n)
    obtain ⟨i, _, inside, loc⟩ :=
      reachable_index next ⟨_, _, terminal⟩ (Nat.zero_le _) reached
    exact ⟨i, inside, loc⟩
  · have terminal : FullSsa.step runtime code (pathState joined runtime process value (addIndex joined)) =
        .done [.evExit badarith] (.exited badarith) := by
      cases joined <;> exact add_exit rowsAt runtime process value (fun n eq => numeric ⟨n, eq⟩)
    obtain ⟨i, _, inside, loc⟩ := reachable_index (fun i h => ⟨_, prefix_step rowsAt runtime process value i h⟩)
      ⟨_, _, terminal⟩ (Nat.zero_le _) reached
    exact ⟨i, by omega, loc⟩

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

private def relocation (joined : Bool) : ProgramSimulation.Relocation where
  points p q := p.modAtom = q.modAtom ∧ q.pc = if joined && p.pc == 8 then 7 else p.pc
  slots p _ slot := if joined && p.pc == 8 then (if slot = 2 then some 0 else none) else some slot
  injective := by
    intro p _ x y dst left right
    change (if joined && p.pc == 8 then (if x = 2 then some 0 else none) else some x) = some dst at left
    change (if joined && p.pc == 8 then (if y = 2 then some 0 else none) else some y) = some dst at right
    by_cases moved : (joined && p.pc == 8) = true
    · rw [ite_eq_left moved] at left right
      split at left <;> split at right <;> simp_all
    · rw [ite_eq_right moved] at left right
      exact Option.some.inj (left.trans right.symm)

private theorem same_registers (joined : Bool) {pc : Nat} (outside : pc ≠ 8) (regs : RegFile) :
    ProgramSimulation.Registers ((relocation joined).slots ⟨31, pc⟩ ⟨31, pc⟩) regs regs := by
  intro l r bound
  have equal : l = r := by cases joined <;> simpa [relocation, outside] using bound
  rw [equal]

private theorem same_entry (joined : Bool) (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement (relocation joined) (start process value) (start process value) :=
  ⟨⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 0 ≠ 8) _, rfl, rfl, rfl, rfl⟩,
    .nil, rfl⟩

private theorem saved_agrees (joined : Bool) (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.ContinuationAgreement (relocation joined) (saved runtime process value)
      (saved runtime process value) :=
  ⟨⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 4 ≠ 8) _, rfl, rfl, rfl, rfl⟩,
    .cons (by cases joined <;> rfl) .nil⟩

private theorem early_site {source target : FullSsa.Program} {beforeAfter : Bool}
    (sourceRows : CodeRows source beforeAfter) (targetRows : CodeRows target true) (joined : Bool)
    (runtime : Runtime World) (process : Process World) (value : FullVal) (i : Nat) (inside : i < 5) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (pathState beforeAfter runtime process value i) (pathState true runtime process value i) := by
  have sourceCode := code_at sourceRows runtime process value i (by cases beforeAfter <;> simp [addIndex] <;> omega)
  have targetCode := code_at targetRows runtime process value i (by change i ≤ 7; omega)
  interval_cases i
  · exact .reductions sourceCode targetCode ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 1 ≠ 8) _)
  · refine .conditional (choose := true) (read := [(2, value)]) sourceCode targetCode (.constant _) rfl ?_
    exact ⟨rfl, .cons ⟨by cases joined <;> rfl, .register (by cases joined <;> rfl)⟩ .nil,
      ⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 2 ≠ 8) _⟩
  · exact .constant_move
      ⟨⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 2 ≠ 8) _, rfl, rfl, rfl, rfl⟩,
        .nil, rfl⟩ sourceCode targetCode ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 3 ≠ 8) _) (by cases joined <;> rfl)
  · refine .localCall (before := [.param 5]) (after := [.param 5]) (reps := none)
      (sm := .keepMany [5]) (tm := .keepMany [5]) sourceCode targetCode
      (.cons (.register (by cases joined <;> rfl)) .nil) ?_ (.cons (saved_agrees joined runtime process value) .nil)
    intro args
    exact ⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 6 ≠ 8) _, rfl, rfl, rfl, rfl⟩
  · exact .reductions sourceCode targetCode ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 7 ≠ 8) _)

private theorem addition_site {source target : FullSsa.Program} {beforeAfter : Bool}
    (sourceRows : CodeRows source beforeAfter) (targetRows : CodeRows target true) (joined : Bool)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (resumed runtime process value) (resumed runtime process value) := by
  have sourceCode := add_fetch sourceRows runtime process value
  have targetCode := add_fetch targetRows runtime process value
  have operands : List.Forall₂ (ProgramSimulation.OperandAgreement
      ((relocation joined).slots (resumed runtime process value).frame.point
        (resumed runtime process value).frame.point)) addition.args addition.args :=
    .cons (.register (by cases joined <;> rfl)) (.cons (.register (by cases joined <;> rfl)) .nil)
  by_cases numeric : ∃ n, value = .int n
  · obtain ⟨n, rfl⟩ := numeric
    exact .primitive (args := [.int n, passed]) (results := [.int (n + 27)]) (first := []) (last := [])
      sourceCode targetCode operands rfl rfl rfl rfl rfl ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 5 ≠ 8) _) (.cons (by cases joined <;> rfl) .nil) rfl
  · have eval : addition.op.eval runtime 31 (resumed runtime process value).process [value, passed] =
        .failed badarith (resumed runtime process value).process [] := by
      cases value <;> first | exact (numeric ⟨_, rfl⟩).elim | rfl
    exact .raisePrimitive sourceCode targetCode operands rfl eval eval rfl rfl rfl

private theorem final_site {source target : FullSsa.Program} {beforeAfter : Bool}
    (sourceRows : CodeRows source beforeAfter) (targetRows : CodeRows target true) (joined : Bool)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (summed runtime process value) (summed runtime process value) :=
  .returns (return_fetch sourceRows runtime process value) (return_fetch targetRows runtime process value)
    (.cons (.register (by cases joined <;> rfl)) .nil)

private theorem callee_return (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) :
    ProgramSimulation.Site runtime (before atoms) (merged atoms) (relocation true)
      (calleeBody runtime process value) (calleeChecked runtime process value) :=
  .returns (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil)

private theorem callee_agrees (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement (relocation true)
      (calleeBody runtime process value) (calleeChecked runtime process value) := by
  refine ⟨⟨⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩, .cons (saved_agrees true runtime process value) .nil, rfl⟩
  intro left right bound
  change (if left = 2 then some 0 else none) = some right at bound
  split at bound
  · rename_i slot
    obtain rfl : left = 2 := slot
    obtain rfl := Option.some.inj bound.symm
    rfl
  · cases bound

private def removed_edge (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output callee mergedCallee 1#u32)
    (edit : MergeBlocks.Join callee.blocks plan.rows 0#usize plan.initial plan.table)
    (b : edit.b = 1#usize) (pred : edit.predecessor = callee.blocks.val[0])
    (succ : edit.successor = callee.blocks.val[1]) (incoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    MergeBlocks.RemovedEdge plan (before atoms) (calleeChecked runtime process value) := by
  have args : edit.args = vec [0#u32] := by
    have jumped := edit.jump
    rw [pred] at jumped
    have exactJump : ssa.SsaTerm.Jump 1#u32 (vec [0#u32]) = .Jump (UScalar.cast .U32 edit.b) edit.args := jumped
    exact (ssa.SsaTerm.Jump.inj exactJump).2.symm
  have params : edit.successor.params = vec [1#u32] :=
    (congrArg ssa.SsaBlock.params succ).trans (by with_unfolding_all rfl)
  exact
    { before := callee.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
      oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
      prefixPlan := .refl _, suffixPlan := .refl _
      nonEntry := by rw [b]; decide
      oneIncoming := incoming, increment := by with_unfolding_all rfl
      f := callee, rows := rfl, base := 6, entry := [0#u32], localEntry := fun _ => none
      point := by rw [pred]; with_unfolding_all rfl
      arity := by rw [args, params]; rfl
      code := by rw [pred]; with_unfolding_all rfl
      values := [(2, passed)]
      read := by rw [args, params]; with_unfolding_all rfl }

private theorem merge_index {i j : Nat} (hi : i ≤ 8) (hj : j ≤ 7)
    (related : pc true j = (if pc false i = 8 then 7 else pc false i)) :
    j = if i ≤ 5 then i else i - 1 := by
  interval_cases i <;> interval_cases j <;> first | rfl | cases related

private theorem merge_cover (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output callee mergedCallee 1#u32)
    (s t : State World)
    (reached : ProgramSimulation.PairedReachable (FullSsa.step runtime (before atoms))
      (FullSsa.step runtime (merged atoms)) (start process value) (start process value) s t)
    (related : ProgramSimulation.StateAgreement (relocation true) s t) :
    MergeBlocks.Site runtime (before atoms) (merged atoms) (relocation true) plan s t := by
  obtain ⟨i, hi, rfl⟩ := reach_path (before_rows atoms) runtime process value reached.reachable.1
  obtain ⟨j, hj, rfl⟩ := reach_path (merged_rows atoms) runtime process value reached.reachable.2
  have points := related.frame.location
  rw [path_point false runtime process value i hi, path_point true runtime process value j hj] at points
  have equal := merge_index hi hj (by
    simpa only [relocation, Bool.true_and, beq_iff_eq] using points.2)
  change i ≤ 8 at hi
  subst j
  by_cases early : i < 5
  · have same : (if i ≤ 5 then i else i - 1) = i := ite_eq_left (by omega)
    rw [same]
    exact .unchanged (early_site (before_rows atoms) (merged_rows atoms) true runtime process value i early)
  · interval_cases i
    · obtain ⟨edit, b, pred, succ, inc⟩ := LiftOptimizedTailStage.callee_join plan
      let removed := removed_edge atoms runtime process value plan edit b pred succ inc
      have transfer : (removed.transfer runtime).2 = calleeBody runtime process value := by
        have destination : removed.edit.b.val = 1 := congrArg UScalar.val b
        simp only [MergeBlocks.RemovedEdge.transfer, destination]
        with_unfolding_all rfl
      refine .merged removed ?_ ?_
      · exact transfer ▸ .unchanged (callee_return atoms runtime process value)
      · exact transfer ▸ callee_agrees runtime process value
    · exact .unchanged (callee_return atoms runtime process value)
    · exact .unchanged (addition_site (before_rows atoms) (merged_rows atoms) true runtime process value)
    · exact .unchanged (final_site (before_rows atoms) (merged_rows atoms) true runtime process value)

private theorem compact_cover (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (s t : State World)
    (reached : ProgramSimulation.PairedReachable (FullSsa.step runtime (merged atoms))
      (FullSsa.step runtime (compacted atoms)) (start process value) (start process value) s t)
    (related : ProgramSimulation.StateAgreement (relocation false) s t) :
    ProgramSimulation.Site runtime (merged atoms) (compacted atoms) (relocation false) s t := by
  obtain ⟨i, hi, rfl⟩ := reach_path (merged_rows atoms) runtime process value reached.reachable.1
  obtain ⟨j, hj, rfl⟩ := reach_path (compacted_rows atoms) runtime process value reached.reachable.2
  have points := related.frame.location
  rw [path_point true runtime process value i hi, path_point true runtime process value j hj] at points
  change i ≤ 7 at hi
  change j ≤ 7 at hj
  have same : i = j := by
    have eq : pc true j = pc true i := points.2
    interval_cases i <;> interval_cases j <;> first | rfl | cases eq
  subst j
  by_cases early : i < 5
  · exact early_site (merged_rows atoms) (compacted_rows atoms) false runtime process value i early
  · interval_cases i
    · exact .returns (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil)
    · exact addition_site (merged_rows atoms) (compacted_rows atoms) false runtime process value
    · exact final_site (merged_rows atoms) (compacted_rows atoms) false runtime process value

private theorem no_closures (atoms : alloc.vec.Vec String) :
    (before atoms).funs = (fun _ _ => none) ∧ (merged atoms).funs = (fun _ _ => none) ∧
      (compacted atoms).funs = (fun _ _ => none) := by
  rw [(CoreToFullSsa.program_tables (before_projected atoms)).2,
    (CoreToFullSsa.program_tables (merged_projected atoms)).2,
    (CoreToFullSsa.program_tables (compacted_projected atoms)).2]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext m i
    rcases i with _ | _ | i
    · with_unfolding_all change (if (0 : Nat) ≠ 0 ∨ 31 ≠ m then none else none) = _
      split <;> rfl
    · with_unfolding_all change (if (1 : Nat) ≠ 1 ∨ 31 ≠ m then none else none) = _
      split <;> rfl
    · with_unfolding_all rfl

private theorem boundaries (atoms : alloc.vec.Vec String) :
    StageBoundary (before atoms) (merged atoms) ∧ StageBoundary (merged atoms) (compacted atoms) := by
  obtain ⟨fBefore, fMerged, fCompacted⟩ := no_closures atoms
  exact ⟨⟨fun call => congrArg Option.isSome (call_entry atoms call).1,
    congrArg funSignatures (fMerged.trans fBefore.symm), by with_unfolding_all rfl⟩,
    ⟨fun call => congrArg Option.isSome (call_entry atoms call).2,
    congrArg funSignatures (fCompacted.trans fMerged.symm), by with_unfolding_all rfl⟩⟩

/-- Merge the callee's forwarding edge, then remove its dead row. Both
closed stages preserve the caller's saved frame across CALL and RET. -/
theorem pipeline (atoms : alloc.vec.Vec String) :
    ProductionPipeline (fun _ => True) (before atoms) (compacted atoms) := by
  obtain ⟨mergeBoundary, compactBoundary⟩ := boundaries atoms
  refine .cons (.ofMergeBlocksClosed merge_callee (merged_projected atoms) mergeBoundary ?_)
    (.single (.ofRemoveUnreachableClosed compact_callee (compacted_projected atoms) compactBoundary ?_))
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((call_entry atoms call).1.trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := entry_shape atoms hs
    rw [args]
    exact ⟨relocation true, same_entry true process value, merge_cover atoms runtime process value⟩
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((call_entry atoms call).2.trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := entry_shape atoms ((call_entry atoms call).1.symm.trans hs)
    rw [args]
    refine ⟨relocation false, same_entry false process value, ?_, fun _ => compact_cover atoms runtime process value⟩
    intro equal
    have lengths := congrArg (fun f : ssa.SsaFunction => f.blocks.val.length) equal
    cases lengths

theorem optimized_differs (atoms : alloc.vec.Vec String) : compacted atoms ≠ before atoms := by
  intro equal
  have lengths := congrArg (fun code : FullSsa.Program => (code.blocks 31).size) equal
  change 8 = 9 at lengths
  cases lengths

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
