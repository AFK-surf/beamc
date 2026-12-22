import BeamcProofs.Sim.MachEv

/-!
# BIFCMP-ROW-TRUSTED 2 from the row: a BifCmp call keeps every stack word

The machine half of NONCOLLECT-FRAME-CARRY's frame carry, read from the row rather than trusted:
`RowSat`'s stack rule says each aligned stack word at or above the call's `sp` (`InStack`) is a
written slot of the row, unchanged, or (a collecting row only) a relocated root. BifCmp's row
(`rowOf … (entryOf (.rt .BifCmp))`, the `specSign` kind, an OSBODY row) writes no slot
(`writtenSlots = []`), does not collect and resumes at the next op, so every such word keeps its
value (`bifCmp_stack_kept`). This is the row fact `FrameKept.RowKeepsFrame` (#2105) asks of the
call, stated on the machine; the walk reads the machine's memory through the reads `R` / `R'` at
the call and after it.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec

namespace MachEv

variable {W : Type}

/-- **A non-collecting row that writes no stack slot and resumes at the next op keeps every aligned
stack word** (`RowSat`'s stack rule). -/
theorem RowSat.stack_kept_of_nc {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop}
    {row : AbiRow} {s : State W} {tr : Trace} {s' : State W}
    (h : RowSat arch abi prog runtime signals row s tr s')
    (nc : row.collects = false) (nows : ∀ m, row.writtenSlots m = []) (nx : row.resumes = .next) :
    ∀ a, InStack arch s a → a % 8 = 0 →
      s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) := by
  unfold RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hstk, -⟩ := h
  intro a ha al
  rcases hstk nx a ha al with ⟨base, len, hm, -⟩ | e | ⟨c, -⟩
  · rw [nows] at hm; simp at hm
  · exact e
  · rw [nc] at c; cases c

/-- **BifCmp's row keeps every aligned stack word** at or above the call's `sp` (BIFCMP-ROW-TRUSTED
2, from the row: `writtenSlots = []`, `collects = false`, `resumes = .next`). -/
theorem bifCmp_stack_kept {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop}
    {s : State W} {tr : Trace} {s' : State W}
    (h : RowSat arch abi prog runtime signals
      ((abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .BifCmp)) s tr s') :
    ∀ a, InStack arch s a → a % 8 = 0 →
      s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) :=
  RowSat.stack_kept_of_nc h rfl (fun _ => rfl) rfl

end MachEv

end BeamcProofs.Sim
