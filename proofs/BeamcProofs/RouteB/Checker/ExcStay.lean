import BeamcProofs.RouteB.Checker.KeptStep

/-!
# What keeps the machine's pending exception (EXC-PENDING; P2; x86-64)

`ExcOf` across the steps between a raise and `GetException`, for `CaughtLink.CaughtLink`:

* `excOf_off`: a step at no runtime call that stays in its activation (`KeptStep.silent_mem`: the three words are as they
  were; the heap view grows, so the reason's word represents the same value);
* `excOf_row`: a runtime row that writes none of the three words. If it collects, the reason's word is one of its roots
  (`machRoots`), so it represents the same value after (`Relocated`); the class word is no root and stays.

The trace is the erased one on both sides (`abiReal.traceRepr`), whatever its word is after a collection.
-/

namespace BeamcProofs.RouteB.Checker.ExcStay

open BeamcProofs.RouteB.Checker.CutWhole (WProg)
open BeamcProofs.RouteB.Checker.ExcField (IsExc)
open BeamcProofs.RouteB.Checker.KeptStep (silent_mem)
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (StoreFacts)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec (Runtime Trace Exception)

variable {W : Type} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool} {runtime : Runtime W}

/-- **A step at no runtime call keeps the pending exception.** -/
theorem excOf_off {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (I : FrInv abiReal prog tbl dep s) (x : XExtraSep abiReal prog s)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      StoreFacts prog dep s (s.m.addr b.val off))
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (noc : tbl.calleeAt prog s.func s.m.pc = none) (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (fr : s'.frames = s.frames) (out : s'.outcome = s.outcome)
    (view : (heapView Arch.x86 prog s).Le (heapView Arch.x86 prog s')) {e : Exception}
    (he : ExcOf Arch.x86 abiReal prog s e) : ExcOf Arch.x86 abiReal prog s' e := by
  obtain ⟨-, -, w⟩ := silent_mem st I x store noDiv noc h fr out
  obtain ⟨hc, hr, ht⟩ := he
  refine ⟨?_, ?_, ht⟩
  · rw [w .excClass (.inl rfl)]; exact hc
  · rw [w .excReason (.inr (.inl rfl))]; exact FullRepr.mono view hr

/-- **A runtime row that writes none of the exception words keeps the pending exception**, whether it collects or
not. -/
theorem excOf_row {arch : Arch} {signals : Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : MachEv.State W} {tr : Trace} (sat : RowSat arch abiReal prog runtime signals row s tr s')
    (keeps : ∀ f, IsExc f → row.ctxWrites f = false) (buf : row.TouchesBuf abiReal s.m → XExtraSep abiReal prog s)
    {e : Exception} (he : ExcOf arch abiReal prog s e) : ExcOf arch abiReal prog s' e := by
  obtain ⟨hc, hr, ht⟩ := he
  unfold RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, ca, -, -, ctx, -, heap, -⟩ := sat
  refine ⟨?_, ?_, ht⟩
  · rcases ctx .excClass trivial (keeps _ (.inl rfl)) with h | ⟨-, h | h | ⟨_, h⟩⟩
    · rw [h]; exact hc
    all_goals cases h
  · cases hcol : row.collects with
    | true =>
      rw [if_pos hcol] at heap
      have root : Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .excReason)) ∈
          machRoots arch abiReal prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites := by
        simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter]
        exact .inl (.inr ⟨.excReason, ⟨by simp, by rw [keeps _ (.inr (.inl rfl))]; rfl⟩, rfl⟩)
      have r := (heap.1 buf).1 _ root _ hr
      unfold ctxWord
      rw [ca]
      exact r
    | false =>
      rw [if_neg (by rw [hcol]; decide)] at heap
      rcases ctx .excReason trivial (keeps _ (.inr (.inl rfl))) with h | ⟨h, -⟩
      · rw [h]; exact (heap.2.2.1 buf).1 _ _ hr
      · rw [hcol] at h; cases h

end BeamcProofs.RouteB.Checker.ExcStay
