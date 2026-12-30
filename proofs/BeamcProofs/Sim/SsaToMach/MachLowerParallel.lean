import BeamcProofs.Sim.SsaToMach.MachLowerMoveCycles
import BeamcProofs.Sim.SsaToMach.MachLowerMoveOverflow

namespace BeamcProofs.Sim.SsaToMach.MachLowerParallel

open Aeneas Aeneas.Std Result
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec.Mach
open MachLowerMoves MachLowerMoveEffects MachLowerMoveValues MachLowerMoveInit
open MachLowerMoveReaders MachLowerMoveSchedule MachLowerMoveCycles MachLowerMoveOverflow

/-- The suffix appended by the production mover implements simultaneous
assignment. The untouched-word clause includes both register banks and
disjoint stack, context and overflow words. -/
structure SimultaneousMove (regs : mach.MoveRegs) (base : MoveBases)
    (srcs dsts : List mach.MLoc) (m : MState) (before after : Ops) : Prop where
  suffix : ∃ emitted, after.val = before.val ++ emitted ∧ ∀ op ∈ emitted, MoveOp op
  assigned : ∀ (i : Nat) src dst, srcs[i]? = some src → dsts[i]? = some dst →
    readMoveLoc base (applyMoveOps m (after.val.drop before.val.length)) dst = readMoveLoc base m src
  untouched : ∀ cell, ProtectedCell regs base dsts cell →
    readCell (applyMoveOps m (after.val.drop before.val.length)) cell = readCell m cell
  bases : MoveBaseAgreement regs base (applyMoveOps m (after.val.drop before.val.length))
  operands : ∀ op ∈ after.val.drop before.val.length, CopyOperands regs srcs dsts op

/-- All copies, including the overflow stores, ordinary sweep, cycle saves
and deferred overflow loads, come from the extracted production function. -/
theorem parallel_move_into_sound {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : Slice mach.MLoc} {m : MState} {ops out : Ops}
    (layout : BatchLayout regs base srcs.val dsts.val) (bases : MoveBaseAgreement regs base m)
    (run : mach.parallel_move_into ops regs srcs dsts = ok out) :
    SimultaneousMove regs base srcs.val dsts.val m ops out := by
  have extent := parallel_move_into_extension run
  simp only [mach.parallel_move_into] at run
  obtain ⟨⟨copied, initialized, remaining⟩, initRun, afterInit⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨written, wroteDone, wroteCount⟩, writeRun, afterWrites⟩ := (bind_eq_ok _ _ _).mp afterInit
  obtain ⟨⟨readyDone, readyCount, deferred⟩, deferRun, afterDefers⟩ := (bind_eq_ok _ _ _).mp afterWrites
  obtain ⟨zeros, zeroRun, afterZeros⟩ := (bind_eq_ok _ _ _).mp afterDefers
  obtain ⟨blockers, initCounts, afterCounts⟩ := (bind_eq_ok _ _ _).mp afterZeros
  obtain ⟨⟨moved, redirected⟩, cycles, extraReads⟩ := (bind_eq_ok _ _ _).mp afterCounts
  have size : srcs.len.val = srcs.val.length := Slice.len_val srcs
  obtain ⟨copy, length, count, identity⟩ := initialize_moves size.symm initRun
  have initial : EarlyState regs base m srcs.val dsts.val ops ops initialized remaining 0 := by
    refine ⟨length.trans size, by simpa only [size] using count, by simp [OrdinaryBelow],
      initial_values bases ?_⟩
    intro j src loc atSrc located
    have inside := (List.getElem?_eq_some_iff.mp atSrc).choose
    rcases bool_at (length.trans size) inside with marked | pending
    · rw [row_assigned marked (by simp)] at located
      exact ((identity j (by omega) src loc atSrc located).mp marked).symm
    · rw [row_pending pending] at located
      exact Option.some.inj (located.symm.trans atSrc)
  have writes := extra_writes size copy layout initial writeRun
  obtain ⟨rows, remainingOK, afterDefer⟩ := defer_extra_reads size copy writes deferRun
  have zerosOK : ∀ j < srcs.len.val, zeros.val[j]? = some 0#u32 := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32
      (alloc.vec.Vec.new U32) srcs.len 0#u32 rfl
    rw [zeroRun, WP.spec_ok] at spec
    intro j inside
    have index : j < srcs.val.length := size ▸ inside
    rw [spec]
    simp [List.resize, alloc.vec.Vec.new, index]
  have copiedLength : copied.val.length = srcs.len.val := (congrArg List.length copy).trans size.symm
  have counts := initialize_counts copiedLength zerosOK initCounts
  have entry : SweepState regs base m srcs.val dsts.val deferred.val ops written copied
      readyDone readyCount blockers := by
    exact ⟨by simpa only [copy] using rows, by simpa only [copy] using afterDefer, remainingOK,
      by simpa only [size] using counts⟩
  obtain ⟨finished, finalRows, assigned, finalValues⟩ := cycles_sound size layout entry cycles
  have result := finish_extra_reads layout (by simpa only [size] using assigned)
    finalRows finalValues extraReads
  exact ⟨extent, result.readRow, result.untouched, result.bases, result.operands⟩

/-- The hot and cold emission paths use the same verified mover. -/
theorem parallel_move_sound {base : MoveBases} {srcs dsts : Slice mach.MLoc}
    {m : MState} {before after : mach.Sel} {regs : mach.MoveRegs}
    (getRegs : mach.MoveRegs.new before.ri = ok regs)
    (layout : BatchLayout regs base srcs.val dsts.val) (bases : MoveBaseAgreement regs base m)
    (run : mach.parallel_move before srcs dsts = ok after) :
    SimultaneousMove regs base srcs.val dsts.val m
      (if before.in_cold then before.cold else before.ops)
      (if before.in_cold then after.cold else after.ops) := by
  simp only [mach.parallel_move, getRegs, bind_ok] at run
  split at run
  · rename_i cold
    obtain ⟨_, moved, finish⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finish
    simpa only [ite_eq_left cold] using parallel_move_into_sound layout bases moved
  · rename_i hot
    obtain ⟨_, moved, finish⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finish
    simpa only [ite_eq_right hot] using parallel_move_into_sound layout bases moved

theorem SimultaneousMove.trace {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List mach.MLoc} {m : MState} {before after : Ops}
    (sound : SimultaneousMove regs base srcs dsts m before after)
    (entry : m.pc = before.val.length)
    (valid : ∀ op ∈ after.val.drop before.val.length, MoveExecutable op) :
    Star (machLTS after.val) m []
      ((applyMoveOps m (after.val.drop before.val.length)).goto after.val.length) := by
  obtain ⟨moves, appended, _⟩ := sound.suffix
  rw [appended, List.drop_left] at valid ⊢
  rw [List.length_append]
  have programEq : before.val ++ moves ++ [] = before.val ++ moves := by simp
  exact programEq ▸ move_trace before.val moves [] m entry valid

end BeamcProofs.Sim.SsaToMach.MachLowerParallel
